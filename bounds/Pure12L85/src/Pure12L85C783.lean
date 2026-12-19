import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210435 : CertTree := (.conflictDup 4 7 8 11)
theorem t210435_ok : checkTreeNode 12 85 17 [1,10,9,15,7,6,8,4,16,2,3] [] [] t210435 = true := by
  decide +kernel
def t210434 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210434_ok : checkTreeNode 12 85 17 [1,10,9,15,7,6,8,4,0,2,3] [16] [] t210434 = true := by
  decide +kernel
def t208915 : CertTree := (.conflictDup 0 4 8 11)
theorem t208915_ok : checkTreeNode 12 85 16 [1,3,15,5,6,7,12,9,14,8,2] [] [] t208915 = true := by
  decide +kernel
def t208914 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208914_ok : checkTreeNode 12 85 16 [1,3,0,5,6,7,12,9,14,8,2] [15] [] t208914 = true := by
  decide +kernel
def t208913 : CertTree := (.conflictDup 0 3 8 11)
theorem t208913_ok : checkTreeNode 12 85 16 [1,10,9,0,7,6,8,4,15,2,3] [] [] t208913 = true := by
  decide +kernel
def t208912 : CertTree := (.branch false t210434 [(8,t210435)])
theorem t208912_ok : checkTreeNode 12 85 16 [1,10,9,15,7,6,8,4,0,2,3] [] [] t208912 = true := by
  dsimp only [t208912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210434_ok,t210435_ok]
  decide +kernel
def t208911 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208911_ok : checkTreeNode 12 85 16 [1,10,9,0,7,6,8,4,0,2,3] [15] [] t208911 = true := by
  decide +kernel
def t204012 : CertTree := (.conflictDup 5 7 7 9)
theorem t204012_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,14,12,9,8,2] [] [] t204012 = true := by
  decide +kernel
def t204011 : CertTree := (.conflictDup 2 4 8 11)
theorem t204011_ok : checkTreeNode 12 85 15 [1,3,14,5,6,7,0,12,9,8,2] [] [] t204011 = true := by
  decide +kernel
def t204010 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204010_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,0,12,9,8,2] [14] [] t204010 = true := by
  decide +kernel
def t204009 : CertTree := (.conflictDup 5 7 7 9)
theorem t204009_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,14,9,12,8,2] [] [] t204009 = true := by
  decide +kernel
def t204008 : CertTree := (.conflictDup 1 4 8 11)
theorem t204008_ok : checkTreeNode 12 85 15 [1,3,14,5,6,7,0,9,12,8,2] [] [] t204008 = true := by
  decide +kernel
def t204007 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204007_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,0,9,12,8,2] [14] [] t204007 = true := by
  decide +kernel
def t204006 : CertTree := (.branch false t208914 [(2,t208915)])
theorem t204006_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,12,9,14,8,2] [] [] t204006 = true := by
  dsimp only [t204006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208914_ok,t208915_ok]
  decide +kernel
def t204005 : CertTree := (.conflictDup 1 5 5 8)
theorem t204005_ok : checkTreeNode 12 85 15 [1,3,14,5,6,7,12,9,0,8,2] [] [] t204005 = true := by
  decide +kernel
def t204004 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204004_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,12,9,0,8,2] [14] [] t204004 = true := by
  decide +kernel
def t204003 : CertTree := (.conflictDup 4 7 8 10)
theorem t204003_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,9,12,14,8,2] [] [] t204003 = true := by
  decide +kernel
def t204002 : CertTree := (.conflictDup 1 5 5 8)
theorem t204002_ok : checkTreeNode 12 85 15 [1,3,14,5,6,7,9,12,0,8,2] [] [] t204002 = true := by
  decide +kernel
def t204001 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204001_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,9,12,0,8,2] [14] [] t204001 = true := by
  decide +kernel
def t204000 : CertTree := (.conflictDup 5 7 8 11)
theorem t204000_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,14,8,9,10,2] [] [] t204000 = true := by
  decide +kernel
def t203999 : CertTree := (.conflictDup 2 4 8 10)
theorem t203999_ok : checkTreeNode 12 85 15 [1,3,14,5,6,7,0,8,9,10,2] [] [] t203999 = true := by
  decide +kernel
def t203998 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t203998_ok : checkTreeNode 12 85 15 [1,3,0,5,6,7,0,8,9,10,2] [14] [] t203998 = true := by
  decide +kernel
def t203990 : CertTree := (.conflictDup 0 3 8 11)
theorem t203990_ok : checkTreeNode 12 85 15 [1,8,10,12,0,6,7,4,14,2,3] [] [] t203990 = true := by
  decide +kernel
def t203989 : CertTree := (.conflictDup 0 4 4 8)
theorem t203989_ok : checkTreeNode 12 85 15 [1,8,10,12,14,6,7,4,0,2,3] [] [] t203989 = true := by
  decide +kernel
def t203988 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203988_ok : checkTreeNode 12 85 15 [1,8,10,12,0,6,7,4,0,2,3] [14] [] t203988 = true := by
  decide +kernel
def t203987 : CertTree := (.branch false t208911 [(3,t208912),(8,t208913)])
theorem t203987_ok : checkTreeNode 12 85 15 [1,10,9,0,7,6,8,4,0,2,3] [] [] t203987 = true := by
  dsimp only [t203987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208911_ok,t208912_ok,t208913_ok]
  decide +kernel
def t192159 : CertTree := (.branch false t204010 [(2,t204011),(6,t204012)])
theorem t192159_ok : checkTreeNode 12 85 14 [1,3,0,5,6,7,0,12,9,8,2] [] [] t192159 = true := by
  dsimp only [t192159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204010_ok,t204011_ok,t204012_ok]
  decide +kernel
def t192158 : CertTree := (.branch false t204007 [(2,t204008),(6,t204009)])
theorem t192158_ok : checkTreeNode 12 85 14 [1,3,0,5,6,7,0,9,12,8,2] [] [] t192158 = true := by
  dsimp only [t192158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204007_ok,t204008_ok,t204009_ok]
  decide +kernel
def t192157 : CertTree := (.branch false t204004 [(2,t204005),(8,t204006)])
theorem t192157_ok : checkTreeNode 12 85 14 [1,3,0,5,6,7,12,9,0,8,2] [] [] t192157 = true := by
  dsimp only [t192157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204004_ok,t204005_ok,t204006_ok]
  decide +kernel
def t192156 : CertTree := (.branch false t204001 [(2,t204002),(8,t204003)])
theorem t192156_ok : checkTreeNode 12 85 14 [1,3,0,5,6,7,9,12,0,8,2] [] [] t192156 = true := by
  dsimp only [t192156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204001_ok,t204002_ok,t204003_ok]
  decide +kernel
def t192155 : CertTree := (.branch false t203998 [(2,t203999),(6,t204000)])
theorem t192155_ok : checkTreeNode 12 85 14 [1,3,0,5,6,7,0,8,9,10,2] [] [] t192155 = true := by
  dsimp only [t192155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203998_ok,t203999_ok,t204000_ok]
  decide +kernel
def t192111 : CertTree := (.branch false t203988 [(4,t203989),(8,t203990)])
theorem t192111_ok : checkTreeNode 12 85 14 [1,8,10,12,0,6,7,4,0,2,3] [] [] t192111 = true := by
  dsimp only [t192111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203988_ok,t203989_ok,t203990_ok]
  decide +kernel
def t192110 : CertTree := (.advance 5 7 t203987)
theorem t192110_ok : checkTreeNode 12 85 14 [1,10,9,0,7,6,8,4,0,2,3] [] [] t192110 = true := by
  dsimp only [t192110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203987_ok]
  decide +kernel
def t192109 : CertTree := (.conflictDup 5 8 8 11)
theorem t192109_ok : checkTreeNode 12 85 14 [1,10,9,7,0,6,8,4,13,2,3] [] [] t192109 = true := by
  decide +kernel
def t192108 : CertTree := (.conflictDup 0 4 4 7)
theorem t192108_ok : checkTreeNode 12 85 14 [1,10,9,7,13,6,8,4,0,2,3] [] [] t192108 = true := by
  decide +kernel
def t192107 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192107_ok : checkTreeNode 12 85 14 [1,10,9,7,0,6,8,4,0,2,3] [13] [] t192107 = true := by
  decide +kernel
def t168340 : CertTree := (.advance 4 6 t192159)
theorem t168340_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,0,12,9,8,2] [] [] t168340 = true := by
  dsimp only [t168340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192159_ok]
  decide +kernel
def t168339 : CertTree := (.conflictDup 5 7 8 11)
theorem t168339_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,12,0,9,8,2] [] [] t168339 = true := by
  decide +kernel
def t168338 : CertTree := (.conflictDup 2 4 8 10)
theorem t168338_ok : checkTreeNode 12 85 13 [1,3,12,5,6,7,0,0,9,8,2] [] [] t168338 = true := by
  decide +kernel
def t168337 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t168337_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,0,0,9,8,2] [12] [] t168337 = true := by
  decide +kernel
def t168336 : CertTree := (.advance 4 6 t192158)
theorem t168336_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,0,9,12,8,2] [] [] t168336 = true := by
  dsimp only [t168336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192158_ok]
  decide +kernel
def t168335 : CertTree := (.advance 4 6 t192157)
theorem t168335_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,12,9,0,8,2] [] [] t168335 = true := by
  dsimp only [t168335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192157_ok]
  decide +kernel
def t168334 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168334_ok : checkTreeNode 12 85 13 [1,3,12,5,6,7,0,9,0,8,2] [] [] t168334 = true := by
  decide +kernel
def t168333 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168333_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,0,9,0,8,2] [12] [] t168333 = true := by
  decide +kernel
def t168332 : CertTree := (.conflictDup 4 7 8 11)
theorem t168332_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,9,0,12,8,2] [] [] t168332 = true := by
  decide +kernel
def t168331 : CertTree := (.advance 4 6 t192156)
theorem t168331_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,9,12,0,8,2] [] [] t168331 = true := by
  dsimp only [t168331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192156_ok]
  decide +kernel
def t168330 : CertTree := (.conflictDup 0 3 5 7)
theorem t168330_ok : checkTreeNode 12 85 13 [1,3,12,5,6,7,9,0,0,8,2] [] [] t168330 = true := by
  decide +kernel
def t168329 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168329_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,9,0,0,8,2] [12] [] t168329 = true := by
  decide +kernel
def t168328 : CertTree := (.advance 4 6 t192155)
theorem t168328_ok : checkTreeNode 12 85 13 [1,3,0,5,6,7,0,8,9,10,2] [] [] t168328 = true := by
  dsimp only [t168328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192155_ok]
  decide +kernel
def t168250 : CertTree := (.conflictDup 5 8 8 11)
theorem t168250_ok : checkTreeNode 12 85 13 [1,8,10,0,0,6,7,4,12,2,3] [] [] t168250 = true := by
  decide +kernel
def t168249 : CertTree := (.conflictDup 1 3 4 6)
theorem t168249_ok : checkTreeNode 12 85 13 [1,8,10,0,12,6,7,4,0,2,3] [] [] t168249 = true := by
  decide +kernel
def t168248 : CertTree := (.advance 5 7 t192111)
theorem t168248_ok : checkTreeNode 12 85 13 [1,8,10,12,0,6,7,4,0,2,3] [] [] t168248 = true := by
  dsimp only [t168248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192111_ok]
  decide +kernel
def t168247 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t168247_ok : checkTreeNode 12 85 13 [1,8,10,0,0,6,7,4,0,2,3] [12] [] t168247 = true := by
  decide +kernel
def t168246 : CertTree := (.advance 4 6 t192110)
theorem t168246_ok : checkTreeNode 12 85 13 [1,10,9,0,7,6,8,4,0,2,3] [] [] t168246 = true := by
  dsimp only [t168246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192110_ok]
  decide +kernel
def t168245 : CertTree := (.conflictDup 6 8 8 10)
theorem t168245_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,10,4,12,2,3] [] [] t168245 = true := by
  decide +kernel
def t168244 : CertTree := (.conflictDup 1 3 5 8)
theorem t168244_ok : checkTreeNode 12 85 13 [1,8,12,11,7,6,10,4,0,2,3] [] [] t168244 = true := by
  decide +kernel
def t168243 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168243_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,10,4,0,2,3] [12] [] t168243 = true := by
  decide +kernel
def t168242 : CertTree := (.conflictDup 3 5 8 11)
theorem t168242_ok : checkTreeNode 12 85 13 [1,8,11,10,7,6,0,4,12,2,3] [] [] t168242 = true := by
  decide +kernel
def t168241 : CertTree := (.conflictDup 1 4 4 8)
theorem t168241_ok : checkTreeNode 12 85 13 [1,8,11,10,7,6,12,4,0,2,3] [] [] t168241 = true := by
  decide +kernel
def t168240 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168240_ok : checkTreeNode 12 85 13 [1,8,11,10,7,6,0,4,0,2,3] [12] [] t168240 = true := by
  decide +kernel
def t168239 : CertTree := (.conflictDup 5 7 8 11)
theorem t168239_ok : checkTreeNode 12 85 13 [1,8,10,0,7,6,11,4,12,2,3] [] [] t168239 = true := by
  decide +kernel
def t168238 : CertTree := (.conflictDup 0 3 3 5)
theorem t168238_ok : checkTreeNode 12 85 13 [1,8,10,12,7,6,11,4,0,2,3] [] [] t168238 = true := by
  decide +kernel
def t168237 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168237_ok : checkTreeNode 12 85 13 [1,8,10,0,7,6,11,4,0,2,3] [12] [] t168237 = true := by
  decide +kernel
def t168236 : CertTree := (.branch false t192107 [(4,t192108),(8,t192109)])
theorem t168236_ok : checkTreeNode 12 85 13 [1,10,9,7,0,6,8,4,0,2,3] [] [] t168236 = true := by
  dsimp only [t168236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192107_ok,t192108_ok,t192109_ok]
  decide +kernel
def t168235 : CertTree := (.conflictDup 4 6 8 11)
theorem t168235_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,10,4,12,2,3] [] [] t168235 = true := by
  decide +kernel
def t168234 : CertTree := (.conflictDup 1 3 5 8)
theorem t168234_ok : checkTreeNode 12 85 13 [1,8,12,7,11,6,10,4,0,2,3] [] [] t168234 = true := by
  decide +kernel
def t168233 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168233_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,10,4,0,2,3] [12] [] t168233 = true := by
  decide +kernel
def t168232 : CertTree := (.conflictDup 3 5 8 11)
theorem t168232_ok : checkTreeNode 12 85 13 [1,8,11,7,10,6,0,4,12,2,3] [] [] t168232 = true := by
  decide +kernel
def t168231 : CertTree := (.conflictDup 4 6 6 8)
theorem t168231_ok : checkTreeNode 12 85 13 [1,8,11,7,10,6,12,4,0,2,3] [] [] t168231 = true := by
  decide +kernel
def t168230 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168230_ok : checkTreeNode 12 85 13 [1,8,11,7,10,6,0,4,0,2,3] [12] [] t168230 = true := by
  decide +kernel
def t168229 : CertTree := (.conflictDup 1 3 8 11)
theorem t168229_ok : checkTreeNode 12 85 13 [1,10,7,0,8,6,9,4,12,2,3] [] [] t168229 = true := by
  decide +kernel
def t168228 : CertTree := (.conflictDup 2 4 5 8)
theorem t168228_ok : checkTreeNode 12 85 13 [1,10,7,12,8,6,9,4,0,2,3] [] [] t168228 = true := by
  decide +kernel
def t168227 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t168227_ok : checkTreeNode 12 85 13 [1,10,7,0,8,6,9,4,0,2,3] [12] [] t168227 = true := by
  decide +kernel
def t168226 : CertTree := (.conflictDup 0 3 8 11)
theorem t168226_ok : checkTreeNode 12 85 13 [1,9,7,11,8,6,0,4,12,2,3] [] [] t168226 = true := by
  decide +kernel
def t168225 : CertTree := (.conflictDup 1 3 6 8)
theorem t168225_ok : checkTreeNode 12 85 13 [1,9,7,11,8,6,12,4,0,2,3] [] [] t168225 = true := by
  decide +kernel
def t168224 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168224_ok : checkTreeNode 12 85 13 [1,9,7,11,8,6,0,4,0,2,3] [12] [] t168224 = true := by
  decide +kernel
def t132868 : CertTree := (.branch false t168337 [(2,t168338),(6,t168339),(7,t168340)])
theorem t132868_ok : checkTreeNode 12 85 12 [1,3,0,5,6,7,0,0,9,8,2] [] [] t132868 = true := by
  dsimp only [t132868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168337_ok,t168338_ok,t168339_ok,t168340_ok]
  decide +kernel
def t132867 : CertTree := (.branch false t168333 [(2,t168334),(6,t168335),(8,t168336)])
theorem t132867_ok : checkTreeNode 12 85 12 [1,3,0,5,6,7,0,9,0,8,2] [] [] t132867 = true := by
  dsimp only [t132867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168333_ok,t168334_ok,t168335_ok,t168336_ok]
  decide +kernel
def t132866 : CertTree := (.branch false t168329 [(2,t168330),(7,t168331),(8,t168332)])
theorem t132866_ok : checkTreeNode 12 85 12 [1,3,0,5,6,7,9,0,0,8,2] [] [] t132866 = true := by
  dsimp only [t132866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168329_ok,t168330_ok,t168331_ok,t168332_ok]
  decide +kernel
def t132865 : CertTree := (.advance 9 11 t168328)
theorem t132865_ok : checkTreeNode 12 85 12 [1,3,0,5,6,7,0,8,9,10,2] [] [] t132865 = true := by
  dsimp only [t132865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168328_ok]
  decide +kernel
def t132784 : CertTree := (.branch false t168247 [(3,t168248),(4,t168249),(8,t168250)])
theorem t132784_ok : checkTreeNode 12 85 12 [1,8,10,0,0,6,7,4,0,2,3] [] [] t132784 = true := by
  dsimp only [t132784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168247_ok,t168248_ok,t168249_ok,t168250_ok]
  decide +kernel
def t132783 : CertTree := (.advance 6 8 t168246)
theorem t132783_ok : checkTreeNode 12 85 12 [1,10,9,0,7,6,8,4,0,2,3] [] [] t132783 = true := by
  dsimp only [t132783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168246_ok]
  decide +kernel
def t132782 : CertTree := (.conflictDup 4 6 8 10)
theorem t132782_ok : checkTreeNode 12 85 12 [1,9,0,0,7,6,8,4,11,2,3] [] [] t132782 = true := by
  decide +kernel
def t132781 : CertTree := (.conflictDup 3 5 5 8)
theorem t132781_ok : checkTreeNode 12 85 12 [1,9,0,11,7,6,8,4,0,2,3] [] [] t132781 = true := by
  decide +kernel
def t132780 : CertTree := (.conflictDup 0 3 4 7)
theorem t132780_ok : checkTreeNode 12 85 12 [1,9,11,0,7,6,8,4,0,2,3] [] [] t132780 = true := by
  decide +kernel
def t132779 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132779_ok : checkTreeNode 12 85 12 [1,9,0,0,7,6,8,4,0,2,3] [11] [] t132779 = true := by
  decide +kernel
def t132778 : CertTree := (.conflictDup 4 6 8 10)
theorem t132778_ok : checkTreeNode 12 85 12 [1,9,0,8,7,6,0,4,11,2,3] [] [] t132778 = true := by
  decide +kernel
def t132777 : CertTree := (.conflictDup 3 5 6 8)
theorem t132777_ok : checkTreeNode 12 85 12 [1,9,0,8,7,6,11,4,0,2,3] [] [] t132777 = true := by
  decide +kernel
def t132776 : CertTree := (.conflictDup 0 3 3 6)
theorem t132776_ok : checkTreeNode 12 85 12 [1,9,11,8,7,6,0,4,0,2,3] [] [] t132776 = true := by
  decide +kernel
def t132775 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132775_ok : checkTreeNode 12 85 12 [1,9,0,8,7,6,0,4,0,2,3] [11] [] t132775 = true := by
  decide +kernel
def t132774 : CertTree := (.conflictDup 4 6 8 10)
theorem t132774_ok : checkTreeNode 12 85 12 [1,9,8,0,7,6,0,4,11,2,3] [] [] t132774 = true := by
  decide +kernel
def t132773 : CertTree := (.conflictDup 1 3 5 7)
theorem t132773_ok : checkTreeNode 12 85 12 [1,9,8,0,7,6,11,4,0,2,3] [] [] t132773 = true := by
  decide +kernel
def t132772 : CertTree := (.conflictDup 0 3 3 5)
theorem t132772_ok : checkTreeNode 12 85 12 [1,9,8,11,7,6,0,4,0,2,3] [] [] t132772 = true := by
  decide +kernel
def t132771 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132771_ok : checkTreeNode 12 85 12 [1,9,8,0,7,6,0,4,0,2,3] [11] [] t132771 = true := by
  decide +kernel
def t132770 : CertTree := (.conflictDup 5 7 8 11)
theorem t132770_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,10,4,11,2,3] [] [] t132770 = true := by
  decide +kernel
def t132769 : CertTree := (.branch false t168243 [(2,t168244),(8,t168245)])
theorem t132769_ok : checkTreeNode 12 85 12 [1,8,0,11,7,6,10,4,0,2,3] [] [] t132769 = true := by
  dsimp only [t132769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168243_ok,t168244_ok,t168245_ok]
  decide +kernel
def t132768 : CertTree := (.conflictDup 0 3 5 8)
theorem t132768_ok : checkTreeNode 12 85 12 [1,8,11,0,7,6,10,4,0,2,3] [] [] t132768 = true := by
  decide +kernel
def t132767 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132767_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,10,4,0,2,3] [11] [] t132767 = true := by
  decide +kernel
def t132766 : CertTree := (.conflictDup 4 6 8 10)
theorem t132766_ok : checkTreeNode 12 85 12 [1,8,0,10,7,6,0,4,11,2,3] [] [] t132766 = true := by
  decide +kernel
def t132765 : CertTree := (.conflictDup 3 5 5 7)
theorem t132765_ok : checkTreeNode 12 85 12 [1,8,0,10,7,6,11,4,0,2,3] [] [] t132765 = true := by
  decide +kernel
def t132764 : CertTree := (.branch false t168240 [(6,t168241),(8,t168242)])
theorem t132764_ok : checkTreeNode 12 85 12 [1,8,11,10,7,6,0,4,0,2,3] [] [] t132764 = true := by
  dsimp only [t132764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168240_ok,t168241_ok,t168242_ok]
  decide +kernel
def t132763 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132763_ok : checkTreeNode 12 85 12 [1,8,0,10,7,6,0,4,0,2,3] [11] [] t132763 = true := by
  decide +kernel
def t132762 : CertTree := (.conflictDup 4 6 8 10)
theorem t132762_ok : checkTreeNode 12 85 12 [1,8,10,0,7,6,0,4,11,2,3] [] [] t132762 = true := by
  decide +kernel
def t132761 : CertTree := (.branch false t168237 [(3,t168238),(8,t168239)])
theorem t132761_ok : checkTreeNode 12 85 12 [1,8,10,0,7,6,11,4,0,2,3] [] [] t132761 = true := by
  dsimp only [t132761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168237_ok,t168238_ok,t168239_ok]
  decide +kernel
def t132760 : CertTree := (.conflictDup 1 3 3 5)
theorem t132760_ok : checkTreeNode 12 85 12 [1,8,10,11,7,6,0,4,0,2,3] [] [] t132760 = true := by
  decide +kernel
def t132759 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132759_ok : checkTreeNode 12 85 12 [1,8,10,0,7,6,0,4,0,2,3] [11] [] t132759 = true := by
  decide +kernel
def t132758 : CertTree := (.advance 6 8 t168236)
theorem t132758_ok : checkTreeNode 12 85 12 [1,10,9,7,0,6,8,4,0,2,3] [] [] t132758 = true := by
  dsimp only [t132758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168236_ok]
  decide +kernel
def t132757 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132757_ok : checkTreeNode 12 85 12 [1,9,0,7,0,6,8,4,11,2,3] [] [] t132757 = true := by
  decide +kernel
def t132756 : CertTree := (.conflictDup 3 5 5 8)
theorem t132756_ok : checkTreeNode 12 85 12 [1,9,0,7,11,6,8,4,0,2,3] [] [] t132756 = true := by
  decide +kernel
def t132755 : CertTree := (.conflictDup 2 4 5 8)
theorem t132755_ok : checkTreeNode 12 85 12 [1,9,11,7,0,6,8,4,0,2,3] [] [] t132755 = true := by
  decide +kernel
def t132754 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132754_ok : checkTreeNode 12 85 12 [1,9,0,7,0,6,8,4,0,2,3] [11] [] t132754 = true := by
  decide +kernel
def t132753 : CertTree := (.conflictDup 3 5 7 9)
theorem t132753_ok : checkTreeNode 12 85 12 [1,9,0,7,8,6,0,4,11,2,3] [] [] t132753 = true := by
  decide +kernel
def t132752 : CertTree := (.conflictDup 3 5 6 8)
theorem t132752_ok : checkTreeNode 12 85 12 [1,9,0,7,8,6,11,4,0,2,3] [] [] t132752 = true := by
  decide +kernel
def t132751 : CertTree := (.conflictDup 0 3 3 6)
theorem t132751_ok : checkTreeNode 12 85 12 [1,9,11,7,8,6,0,4,0,2,3] [] [] t132751 = true := by
  decide +kernel
def t132750 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132750_ok : checkTreeNode 12 85 12 [1,9,0,7,8,6,0,4,0,2,3] [11] [] t132750 = true := by
  decide +kernel
def t132749 : CertTree := (.conflictDup 1 3 7 10)
theorem t132749_ok : checkTreeNode 12 85 12 [1,9,8,7,0,6,0,4,11,2,3] [] [] t132749 = true := by
  decide +kernel
def t132748 : CertTree := (.conflictDup 2 4 6 8)
theorem t132748_ok : checkTreeNode 12 85 12 [1,9,8,7,0,6,11,4,0,2,3] [] [] t132748 = true := by
  decide +kernel
def t132747 : CertTree := (.conflictDup 1 3 4 6)
theorem t132747_ok : checkTreeNode 12 85 12 [1,9,8,7,11,6,0,4,0,2,3] [] [] t132747 = true := by
  decide +kernel
def t132746 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132746_ok : checkTreeNode 12 85 12 [1,9,8,7,0,6,0,4,0,2,3] [11] [] t132746 = true := by
  decide +kernel
def t132745 : CertTree := (.conflictDup 5 7 8 11)
theorem t132745_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,10,4,11,2,3] [] [] t132745 = true := by
  decide +kernel
def t132744 : CertTree := (.branch false t168233 [(2,t168234),(8,t168235)])
theorem t132744_ok : checkTreeNode 12 85 12 [1,8,0,7,11,6,10,4,0,2,3] [] [] t132744 = true := by
  dsimp only [t132744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168233_ok,t168234_ok,t168235_ok]
  decide +kernel
def t132743 : CertTree := (.conflictDup 0 3 5 8)
theorem t132743_ok : checkTreeNode 12 85 12 [1,8,11,7,0,6,10,4,0,2,3] [] [] t132743 = true := by
  decide +kernel
def t132742 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132742_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,10,4,0,2,3] [11] [] t132742 = true := by
  decide +kernel
def t132741 : CertTree := (.conflictDup 4 6 8 11)
theorem t132741_ok : checkTreeNode 12 85 12 [1,8,0,7,10,6,0,4,11,2,3] [] [] t132741 = true := by
  decide +kernel
def t132740 : CertTree := (.conflictDup 3 5 5 7)
theorem t132740_ok : checkTreeNode 12 85 12 [1,8,0,7,10,6,11,4,0,2,3] [] [] t132740 = true := by
  decide +kernel
def t132739 : CertTree := (.branch false t168230 [(6,t168231),(8,t168232)])
theorem t132739_ok : checkTreeNode 12 85 12 [1,8,11,7,10,6,0,4,0,2,3] [] [] t132739 = true := by
  dsimp only [t132739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168230_ok,t168231_ok,t168232_ok]
  decide +kernel
def t132738 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132738_ok : checkTreeNode 12 85 12 [1,8,0,7,10,6,0,4,0,2,3] [11] [] t132738 = true := by
  decide +kernel
def t132737 : CertTree := (.conflictDup 2 4 7 10)
theorem t132737_ok : checkTreeNode 12 85 12 [1,8,10,7,0,6,0,4,11,2,3] [] [] t132737 = true := by
  decide +kernel
def t132736 : CertTree := (.conflictDup 2 4 5 7)
theorem t132736_ok : checkTreeNode 12 85 12 [1,8,10,7,0,6,11,4,0,2,3] [] [] t132736 = true := by
  decide +kernel
def t132735 : CertTree := (.conflictDup 2 4 4 6)
theorem t132735_ok : checkTreeNode 12 85 12 [1,8,10,7,11,6,0,4,0,2,3] [] [] t132735 = true := by
  decide +kernel
def t132734 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132734_ok : checkTreeNode 12 85 12 [1,8,10,7,0,6,0,4,0,2,3] [11] [] t132734 = true := by
  decide +kernel
def t132733 : CertTree := (.conflictDup 1 3 8 11)
theorem t132733_ok : checkTreeNode 12 85 12 [1,9,7,0,0,6,8,4,11,2,3] [] [] t132733 = true := by
  decide +kernel
def t132732 : CertTree := (.conflictDup 0 3 4 6)
theorem t132732_ok : checkTreeNode 12 85 12 [1,9,7,0,11,6,8,4,0,2,3] [] [] t132732 = true := by
  decide +kernel
def t132731 : CertTree := (.conflictDup 2 4 5 8)
theorem t132731_ok : checkTreeNode 12 85 12 [1,9,7,11,0,6,8,4,0,2,3] [] [] t132731 = true := by
  decide +kernel
def t132730 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t132730_ok : checkTreeNode 12 85 12 [1,9,7,0,0,6,8,4,0,2,3] [11] [] t132730 = true := by
  decide +kernel
def t132729 : CertTree := (.branch false t168227 [(3,t168228),(8,t168229)])
theorem t132729_ok : checkTreeNode 12 85 12 [1,10,7,0,8,6,9,4,0,2,3] [] [] t132729 = true := by
  dsimp only [t132729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168227_ok,t168228_ok,t168229_ok]
  decide +kernel
def t132728 : CertTree := (.conflictDup 1 3 8 11)
theorem t132728_ok : checkTreeNode 12 85 12 [1,9,7,0,8,6,0,4,11,2,3] [] [] t132728 = true := by
  decide +kernel
def t132727 : CertTree := (.conflictDup 0 3 5 7)
theorem t132727_ok : checkTreeNode 12 85 12 [1,9,7,0,8,6,11,4,0,2,3] [] [] t132727 = true := by
  decide +kernel
def t132726 : CertTree := (.branch false t168224 [(6,t168225),(8,t168226)])
theorem t132726_ok : checkTreeNode 12 85 12 [1,9,7,11,8,6,0,4,0,2,3] [] [] t132726 = true := by
  dsimp only [t132726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168224_ok,t168225_ok,t168226_ok]
  decide +kernel
def t132725 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132725_ok : checkTreeNode 12 85 12 [1,9,7,0,8,6,0,4,0,2,3] [11] [] t132725 = true := by
  decide +kernel
def t132724 : CertTree := (.conflictDup 1 3 8 11)
theorem t132724_ok : checkTreeNode 12 85 12 [1,9,7,8,0,6,0,4,11,2,3] [] [] t132724 = true := by
  decide +kernel
def t132723 : CertTree := (.conflictDup 2 4 6 8)
theorem t132723_ok : checkTreeNode 12 85 12 [1,9,7,8,0,6,11,4,0,2,3] [] [] t132723 = true := by
  decide +kernel
def t132722 : CertTree := (.conflictDup 0 3 4 6)
theorem t132722_ok : checkTreeNode 12 85 12 [1,9,7,8,11,6,0,4,0,2,3] [] [] t132722 = true := by
  decide +kernel
def t132721 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132721_ok : checkTreeNode 12 85 12 [1,9,7,8,0,6,0,4,0,2,3] [11] [] t132721 = true := by
  decide +kernel
def t132720 : CertTree := (.conflictDup 0 3 8 11)
theorem t132720_ok : checkTreeNode 12 85 12 [1,8,7,10,0,6,0,4,11,2,3] [] [] t132720 = true := by
  decide +kernel
def t132719 : CertTree := (.conflictDup 1 3 6 8)
theorem t132719_ok : checkTreeNode 12 85 12 [1,8,7,10,0,6,11,4,0,2,3] [] [] t132719 = true := by
  decide +kernel
def t132718 : CertTree := (.conflictDup 2 4 4 6)
theorem t132718_ok : checkTreeNode 12 85 12 [1,8,7,10,11,6,0,4,0,2,3] [] [] t132718 = true := by
  decide +kernel
def t132717 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132717_ok : checkTreeNode 12 85 12 [1,8,7,10,0,6,0,4,0,2,3] [11] [] t132717 = true := by
  decide +kernel
def t94310 : CertTree := (.advance 3 5 t132868)
theorem t94310_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,0,0,9,8,2] [] [] t94310 = true := by
  dsimp only [t94310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132868_ok]
  decide +kernel
def t94309 : CertTree := (.advance 3 5 t132867)
theorem t94309_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,0,9,0,8,2] [] [] t94309 = true := by
  dsimp only [t94309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132867_ok]
  decide +kernel
def t94308 : CertTree := (.advance 3 5 t132866)
theorem t94308_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,9,0,0,8,2] [] [] t94308 = true := by
  dsimp only [t94308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132866_ok]
  decide +kernel
def t94307 : CertTree := (.conflictDup 3 6 8 10)
theorem t94307_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,0,9,8,10,2] [] [] t94307 = true := by
  decide +kernel
def t94306 : CertTree := (.conflictDup 5 7 7 9)
theorem t94306_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,10,9,8,0,2] [] [] t94306 = true := by
  decide +kernel
def t94305 : CertTree := (.conflictDup 1 3 4 6)
theorem t94305_ok : checkTreeNode 12 85 11 [1,3,10,5,6,7,0,9,8,0,2] [] [] t94305 = true := by
  decide +kernel
def t94304 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94304_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,0,9,8,0,2] [10] [] t94304 = true := by
  decide +kernel
def t94303 : CertTree := (.conflictDup 3 6 8 10)
theorem t94303_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,9,0,8,10,2] [] [] t94303 = true := by
  decide +kernel
def t94302 : CertTree := (.conflictDup 3 6 7 9)
theorem t94302_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,9,10,8,0,2] [] [] t94302 = true := by
  decide +kernel
def t94301 : CertTree := (.conflictDup 1 3 4 6)
theorem t94301_ok : checkTreeNode 12 85 11 [1,3,10,5,6,7,9,0,8,0,2] [] [] t94301 = true := by
  decide +kernel
def t94300 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94300_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,9,0,8,0,2] [10] [] t94300 = true := by
  decide +kernel
def t94299 : CertTree := (.advance 3 5 t132865)
theorem t94299_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,0,8,9,10,2] [] [] t94299 = true := by
  dsimp only [t94299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132865_ok]
  decide +kernel
def t94298 : CertTree := (.conflictDup 5 7 7 9)
theorem t94298_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,10,8,9,0,2] [] [] t94298 = true := by
  decide +kernel
def t94297 : CertTree := (.conflictDup 1 3 4 6)
theorem t94297_ok : checkTreeNode 12 85 11 [1,3,10,5,6,7,0,8,9,0,2] [] [] t94297 = true := by
  decide +kernel
def t94296 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94296_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,0,8,9,0,2] [10] [] t94296 = true := by
  decide +kernel
def t94295 : CertTree := (.conflictDup 4 7 8 11)
theorem t94295_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,8,0,9,10,2] [] [] t94295 = true := by
  decide +kernel
def t94294 : CertTree := (.conflictDup 3 6 6 8)
theorem t94294_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,8,10,9,0,2] [] [] t94294 = true := by
  decide +kernel
def t94293 : CertTree := (.conflictDup 2 4 5 7)
theorem t94293_ok : checkTreeNode 12 85 11 [1,3,10,5,6,7,8,0,9,0,2] [] [] t94293 = true := by
  decide +kernel
def t94292 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94292_ok : checkTreeNode 12 85 11 [1,3,0,5,6,7,8,0,9,0,2] [10] [] t94292 = true := by
  decide +kernel
def t94263 : CertTree := (.conflictDup 4 6 7 9)
theorem t94263_ok : checkTreeNode 12 85 11 [1,0,9,0,8,6,7,4,10,2,3] [] [] t94263 = true := by
  decide +kernel
def t94262 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94262_ok : checkTreeNode 12 85 11 [1,0,9,10,8,6,7,4,0,2,3] [] [] t94262 = true := by
  decide +kernel
def t94261 : CertTree := (.conflictDup 0 2 6 8)
theorem t94261_ok : checkTreeNode 12 85 11 [1,10,9,0,8,6,7,4,0,2,3] [] [] t94261 = true := by
  decide +kernel
def t94260 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94260_ok : checkTreeNode 12 85 11 [1,0,9,0,8,6,7,4,0,2,3] [10] [] t94260 = true := by
  decide +kernel
def t94259 : CertTree := (.conflictDup 4 6 8 11)
theorem t94259_ok : checkTreeNode 12 85 11 [1,0,8,0,9,6,7,4,10,2,3] [] [] t94259 = true := by
  decide +kernel
def t94258 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94258_ok : checkTreeNode 12 85 11 [1,0,8,10,9,6,7,4,0,2,3] [] [] t94258 = true := by
  decide +kernel
def t94257 : CertTree := (.conflictDup 0 2 6 8)
theorem t94257_ok : checkTreeNode 12 85 11 [1,10,8,0,9,6,7,4,0,2,3] [] [] t94257 = true := by
  decide +kernel
def t94256 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94256_ok : checkTreeNode 12 85 11 [1,0,8,0,9,6,7,4,0,2,3] [10] [] t94256 = true := by
  decide +kernel
def t94255 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t94255_ok : checkTreeNode 12 85 11 [1,8,0,0,0,6,7,4,10,2,3] [] [] t94255 = true := by
  decide +kernel
def t94254 : CertTree := (.dual 8 [(1,p 0x172d2814938d24318818c2),(4,p 0x1218c6)] [])
theorem t94254_ok : checkTreeNode 12 85 11 [1,8,0,0,10,6,7,4,0,2,3] [] [] t94254 = true := by
  decide +kernel
def t94253 : CertTree := (.dual 11 [(1,p 0x5cb4a05a4e29262239482c418820c2),(3,p 0x529418c6),(1,p 0x18c6)] [])
theorem t94253_ok : checkTreeNode 12 85 11 [1,8,0,10,0,6,7,4,0,2,3] [] [] t94253 = true := by
  decide +kernel
def t94252 : CertTree := (.advance 6 8 t132784)
theorem t94252_ok : checkTreeNode 12 85 11 [1,8,10,0,0,6,7,4,0,2,3] [] [] t94252 = true := by
  dsimp only [t94252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132784_ok]
  decide +kernel
def t94251 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t94251_ok : checkTreeNode 12 85 11 [1,8,0,0,0,6,7,4,0,2,3] [10] [] t94251 = true := by
  decide +kernel
def t94250 : CertTree := (.conflictDup 6 8 8 10)
theorem t94250_ok : checkTreeNode 12 85 11 [1,0,9,0,7,6,8,4,10,2,3] [] [] t94250 = true := by
  decide +kernel
def t94249 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94249_ok : checkTreeNode 12 85 11 [1,0,9,10,7,6,8,4,0,2,3] [] [] t94249 = true := by
  decide +kernel
def t94248 : CertTree := (.advance 0 2 t132783)
theorem t94248_ok : checkTreeNode 12 85 11 [1,10,9,0,7,6,8,4,0,2,3] [] [] t94248 = true := by
  dsimp only [t94248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132783_ok]
  decide +kernel
def t94247 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94247_ok : checkTreeNode 12 85 11 [1,0,9,0,7,6,8,4,0,2,3] [10] [] t94247 = true := by
  decide +kernel
def t94246 : CertTree := (.branch false t132779 [(2,t132780),(3,t132781),(8,t132782)])
theorem t94246_ok : checkTreeNode 12 85 11 [1,9,0,0,7,6,8,4,0,2,3] [] [] t94246 = true := by
  dsimp only [t94246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132779_ok,t132780_ok,t132781_ok,t132782_ok]
  decide +kernel
def t94245 : CertTree := (.branch false t132775 [(2,t132776),(6,t132777),(8,t132778)])
theorem t94245_ok : checkTreeNode 12 85 11 [1,9,0,8,7,6,0,4,0,2,3] [] [] t94245 = true := by
  dsimp only [t94245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132775_ok,t132776_ok,t132777_ok,t132778_ok]
  decide +kernel
def t94244 : CertTree := (.branch false t132771 [(3,t132772),(6,t132773),(8,t132774)])
theorem t94244_ok : checkTreeNode 12 85 11 [1,9,8,0,7,6,0,4,0,2,3] [] [] t94244 = true := by
  dsimp only [t94244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132771_ok,t132772_ok,t132773_ok,t132774_ok]
  decide +kernel
def t94243 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t94243_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,0,4,10,2,3] [] [] t94243 = true := by
  decide +kernel
def t94242 : CertTree := (.branch false t132767 [(2,t132768),(3,t132769),(8,t132770)])
theorem t94242_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,10,4,0,2,3] [] [] t94242 = true := by
  dsimp only [t94242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132767_ok,t132768_ok,t132769_ok,t132770_ok]
  decide +kernel
def t94241 : CertTree := (.branch false t132763 [(2,t132764),(6,t132765),(8,t132766)])
theorem t94241_ok : checkTreeNode 12 85 11 [1,8,0,10,7,6,0,4,0,2,3] [] [] t94241 = true := by
  dsimp only [t94241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132763_ok,t132764_ok,t132765_ok,t132766_ok]
  decide +kernel
def t94240 : CertTree := (.branch false t132759 [(3,t132760),(6,t132761),(8,t132762)])
theorem t94240_ok : checkTreeNode 12 85 11 [1,8,10,0,7,6,0,4,0,2,3] [] [] t94240 = true := by
  dsimp only [t94240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132759_ok,t132760_ok,t132761_ok,t132762_ok]
  decide +kernel
def t94239 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94239_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,0,4,0,2,3] [10] [] t94239 = true := by
  decide +kernel
def t94238 : CertTree := (.conflictDup 6 8 8 10)
theorem t94238_ok : checkTreeNode 12 85 11 [1,0,9,7,0,6,8,4,10,2,3] [] [] t94238 = true := by
  decide +kernel
def t94237 : CertTree := (.conflictDup 2 4 4 6)
theorem t94237_ok : checkTreeNode 12 85 11 [1,0,9,7,10,6,8,4,0,2,3] [] [] t94237 = true := by
  decide +kernel
def t94236 : CertTree := (.advance 0 2 t132758)
theorem t94236_ok : checkTreeNode 12 85 11 [1,10,9,7,0,6,8,4,0,2,3] [] [] t94236 = true := by
  dsimp only [t94236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132758_ok]
  decide +kernel
def t94235 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94235_ok : checkTreeNode 12 85 11 [1,0,9,7,0,6,8,4,0,2,3] [10] [] t94235 = true := by
  decide +kernel
def t94234 : CertTree := (.branch false t132754 [(2,t132755),(4,t132756),(8,t132757)])
theorem t94234_ok : checkTreeNode 12 85 11 [1,9,0,7,0,6,8,4,0,2,3] [] [] t94234 = true := by
  dsimp only [t94234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132754_ok,t132755_ok,t132756_ok,t132757_ok]
  decide +kernel
def t94233 : CertTree := (.branch false t132750 [(2,t132751),(6,t132752),(8,t132753)])
theorem t94233_ok : checkTreeNode 12 85 11 [1,9,0,7,8,6,0,4,0,2,3] [] [] t94233 = true := by
  dsimp only [t94233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132750_ok,t132751_ok,t132752_ok,t132753_ok]
  decide +kernel
def t94232 : CertTree := (.branch false t132746 [(4,t132747),(6,t132748),(8,t132749)])
theorem t94232_ok : checkTreeNode 12 85 11 [1,9,8,7,0,6,0,4,0,2,3] [] [] t94232 = true := by
  dsimp only [t94232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132746_ok,t132747_ok,t132748_ok,t132749_ok]
  decide +kernel
def t94231 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t94231_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,0,4,10,2,3] [] [] t94231 = true := by
  decide +kernel
def t94230 : CertTree := (.branch false t132742 [(2,t132743),(4,t132744),(8,t132745)])
theorem t94230_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,10,4,0,2,3] [] [] t94230 = true := by
  dsimp only [t94230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132742_ok,t132743_ok,t132744_ok,t132745_ok]
  decide +kernel
def t94229 : CertTree := (.branch false t132738 [(2,t132739),(6,t132740),(8,t132741)])
theorem t94229_ok : checkTreeNode 12 85 11 [1,8,0,7,10,6,0,4,0,2,3] [] [] t94229 = true := by
  dsimp only [t94229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132738_ok,t132739_ok,t132740_ok,t132741_ok]
  decide +kernel
def t94228 : CertTree := (.branch false t132734 [(4,t132735),(6,t132736),(8,t132737)])
theorem t94228_ok : checkTreeNode 12 85 11 [1,8,10,7,0,6,0,4,0,2,3] [] [] t94228 = true := by
  dsimp only [t94228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132734_ok,t132735_ok,t132736_ok,t132737_ok]
  decide +kernel
def t94227 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94227_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,0,4,0,2,3] [10] [] t94227 = true := by
  decide +kernel
def t94226 : CertTree := (.conflictDup 4 6 8 11)
theorem t94226_ok : checkTreeNode 12 85 11 [1,0,7,0,9,6,8,4,10,2,3] [] [] t94226 = true := by
  decide +kernel
def t94225 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94225_ok : checkTreeNode 12 85 11 [1,0,7,10,9,6,8,4,0,2,3] [] [] t94225 = true := by
  decide +kernel
def t94224 : CertTree := (.conflictDup 0 3 5 8)
theorem t94224_ok : checkTreeNode 12 85 11 [1,10,7,0,9,6,8,4,0,2,3] [] [] t94224 = true := by
  decide +kernel
def t94223 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94223_ok : checkTreeNode 12 85 11 [1,0,7,0,9,6,8,4,0,2,3] [10] [] t94223 = true := by
  decide +kernel
def t94222 : CertTree := (.conflictDup 6 8 8 10)
theorem t94222_ok : checkTreeNode 12 85 11 [1,0,7,9,0,6,8,4,10,2,3] [] [] t94222 = true := by
  decide +kernel
def t94221 : CertTree := (.conflictDup 2 4 4 6)
theorem t94221_ok : checkTreeNode 12 85 11 [1,0,7,9,10,6,8,4,0,2,3] [] [] t94221 = true := by
  decide +kernel
def t94220 : CertTree := (.conflictDup 0 3 5 8)
theorem t94220_ok : checkTreeNode 12 85 11 [1,10,7,9,0,6,8,4,0,2,3] [] [] t94220 = true := by
  decide +kernel
def t94219 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t94219_ok : checkTreeNode 12 85 11 [1,0,7,9,0,6,8,4,0,2,3] [10] [] t94219 = true := by
  decide +kernel
def t94218 : CertTree := (.branch false t132730 [(3,t132731),(4,t132732),(8,t132733)])
theorem t94218_ok : checkTreeNode 12 85 11 [1,9,7,0,0,6,8,4,0,2,3] [] [] t94218 = true := by
  dsimp only [t94218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132730_ok,t132731_ok,t132732_ok,t132733_ok]
  decide +kernel
def t94217 : CertTree := (.conflictDup 5 7 8 11)
theorem t94217_ok : checkTreeNode 12 85 11 [1,0,7,0,8,6,9,4,10,2,3] [] [] t94217 = true := by
  decide +kernel
def t94216 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t94216_ok : checkTreeNode 12 85 11 [1,0,7,10,8,6,9,4,0,2,3] [] [] t94216 = true := by
  decide +kernel
def t94215 : CertTree := (.advance 0 2 t132729)
theorem t94215_ok : checkTreeNode 12 85 11 [1,10,7,0,8,6,9,4,0,2,3] [] [] t94215 = true := by
  dsimp only [t94215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132729_ok]
  decide +kernel
def t94214 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t94214_ok : checkTreeNode 12 85 11 [1,0,7,0,8,6,9,4,0,2,3] [10] [] t94214 = true := by
  decide +kernel
def t94213 : CertTree := (.branch false t132725 [(3,t132726),(6,t132727),(8,t132728)])
theorem t94213_ok : checkTreeNode 12 85 11 [1,9,7,0,8,6,0,4,0,2,3] [] [] t94213 = true := by
  dsimp only [t94213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132725_ok,t132726_ok,t132727_ok,t132728_ok]
  decide +kernel
def t94212 : CertTree := (.branch false t132721 [(4,t132722),(6,t132723),(8,t132724)])
theorem t94212_ok : checkTreeNode 12 85 11 [1,9,7,8,0,6,0,4,0,2,3] [] [] t94212 = true := by
  dsimp only [t94212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132721_ok,t132722_ok,t132723_ok,t132724_ok]
  decide +kernel
def t94211 : CertTree := (.conflictDup 1 3 8 11)
theorem t94211_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,0,4,10,2,3] [] [] t94211 = true := by
  decide +kernel
def t94210 : CertTree := (.conflictDup 0 3 5 7)
theorem t94210_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,10,4,0,2,3] [] [] t94210 = true := by
  decide +kernel
def t94209 : CertTree := (.conflictDup 0 3 4 6)
theorem t94209_ok : checkTreeNode 12 85 11 [1,8,7,0,10,6,0,4,0,2,3] [] [] t94209 = true := by
  decide +kernel
def t94208 : CertTree := (.branch false t132717 [(4,t132718),(6,t132719),(8,t132720)])
theorem t94208_ok : checkTreeNode 12 85 11 [1,8,7,10,0,6,0,4,0,2,3] [] [] t94208 = true := by
  dsimp only [t94208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132717_ok,t132718_ok,t132719_ok,t132720_ok]
  decide +kernel
def t94207 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t94207_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,0,4,0,2,3] [10] [] t94207 = true := by
  decide +kernel
def t57464 : CertTree := (.advance 9 11 t94310)
theorem t57464_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,0,9,8,2] [] [] t57464 = true := by
  dsimp only [t57464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94310_ok]
  decide +kernel
def t57463 : CertTree := (.advance 9 11 t94309)
theorem t57463_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,9,0,8,2] [] [] t57463 = true := by
  dsimp only [t57463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94309_ok]
  decide +kernel
def t57462 : CertTree := (.advance 9 11 t94308)
theorem t57462_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,9,0,0,8,2] [] [] t57462 = true := by
  dsimp only [t57462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94308_ok]
  decide +kernel
def t57461 : CertTree := (.conflictDup 0 3 4 6)
theorem t57461_ok : checkTreeNode 12 85 10 [1,3,9,5,6,7,0,0,0,8,2] [] [] t57461 = true := by
  decide +kernel
def t57460 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t57460_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,0,0,8,2] [9] [] t57460 = true := by
  decide +kernel
def t57459 : CertTree := (.conflictDup 3 5 9 11)
theorem t57459_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,0,8,9,2] [] [] t57459 = true := by
  decide +kernel
def t57458 : CertTree := (.branch false t94304 [(2,t94305),(6,t94306),(9,t94307)])
theorem t57458_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,9,8,0,2] [] [] t57458 = true := by
  dsimp only [t57458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94304_ok,t94305_ok,t94306_ok,t94307_ok]
  decide +kernel
def t57457 : CertTree := (.branch false t94300 [(2,t94301),(7,t94302),(9,t94303)])
theorem t57457_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,9,0,8,0,2] [] [] t57457 = true := by
  dsimp only [t57457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94300_ok,t94301_ok,t94302_ok,t94303_ok]
  decide +kernel
def t57456 : CertTree := (.conflictDup 0 3 4 6)
theorem t57456_ok : checkTreeNode 12 85 10 [1,3,9,5,6,7,0,0,8,0,2] [] [] t57456 = true := by
  decide +kernel
def t57455 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57455_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,0,8,0,2] [9] [] t57455 = true := by
  decide +kernel
def t57454 : CertTree := (.conflictDup 3 5 9 11)
theorem t57454_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,8,0,9,2] [] [] t57454 = true := by
  decide +kernel
def t57453 : CertTree := (.branch false t94296 [(2,t94297),(6,t94298),(9,t94299)])
theorem t57453_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,8,9,0,2] [] [] t57453 = true := by
  dsimp only [t57453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94296_ok,t94297_ok,t94298_ok,t94299_ok]
  decide +kernel
def t57452 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c4a4c34618830c2),(1667,p 0x2e4a52)] [])
theorem t57452_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,9,8,0,0,2] [] [] t57452 = true := by
  decide +kernel
def t57451 : CertTree := (.conflictDup 0 3 4 6)
theorem t57451_ok : checkTreeNode 12 85 10 [1,3,9,5,6,7,0,8,0,0,2] [] [] t57451 = true := by
  decide +kernel
def t57450 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57450_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,0,8,0,0,2] [9] [] t57450 = true := by
  decide +kernel
def t57449 : CertTree := (.conflictDup 3 5 9 11)
theorem t57449_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,8,0,0,9,2] [] [] t57449 = true := by
  decide +kernel
def t57448 : CertTree := (.branch false t94292 [(2,t94293),(7,t94294),(9,t94295)])
theorem t57448_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,8,0,9,0,2] [] [] t57448 = true := by
  dsimp only [t57448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94292_ok,t94293_ok,t94294_ok,t94295_ok]
  decide +kernel
def t57447 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c4a4c34618830c2),(1667,p 0x2e4a52)] [])
theorem t57447_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,8,9,0,0,2] [] [] t57447 = true := by
  decide +kernel
def t57446 : CertTree := (.conflictDup 0 3 4 6)
theorem t57446_ok : checkTreeNode 12 85 10 [1,3,9,5,6,7,8,0,0,0,2] [] [] t57446 = true := by
  decide +kernel
def t57445 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t57445_ok : checkTreeNode 12 85 10 [1,3,0,5,6,7,8,0,0,0,2] [9] [] t57445 = true := by
  decide +kernel
def t57402 : CertTree := (.conflictDup 4 6 8 11)
theorem t57402_ok : checkTreeNode 12 85 10 [1,0,0,0,8,6,7,4,9,2,3] [] [] t57402 = true := by
  decide +kernel
def t57401 : CertTree := (.conflictDup 3 5 5 8)
theorem t57401_ok : checkTreeNode 12 85 10 [1,0,0,9,8,6,7,4,0,2,3] [] [] t57401 = true := by
  decide +kernel
def t57400 : CertTree := (.branch false t94260 [(1,t94261),(3,t94262),(8,t94263)])
theorem t57400_ok : checkTreeNode 12 85 10 [1,0,9,0,8,6,7,4,0,2,3] [] [] t57400 = true := by
  dsimp only [t57400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94260_ok,t94261_ok,t94262_ok,t94263_ok]
  decide +kernel
def t57399 : CertTree := (.dual 11 [(1,p 0x2e5a502d2714930f2c418820c2),(3,p 0x1218c6)] [])
theorem t57399_ok : checkTreeNode 12 85 10 [1,9,0,0,8,6,7,4,0,2,3] [] [] t57399 = true := by
  decide +kernel
def t57398 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t57398_ok : checkTreeNode 12 85 10 [1,0,0,0,8,6,7,4,0,2,3] [9] [] t57398 = true := by
  decide +kernel
def t57397 : CertTree := (.conflictDup 6 8 8 10)
theorem t57397_ok : checkTreeNode 12 85 10 [1,0,0,8,0,6,7,4,9,2,3] [] [] t57397 = true := by
  decide +kernel
def t57396 : CertTree := (.conflictDup 3 5 5 8)
theorem t57396_ok : checkTreeNode 12 85 10 [1,0,0,8,9,6,7,4,0,2,3] [] [] t57396 = true := by
  decide +kernel
def t57395 : CertTree := (.conflictDup 2 4 5 8)
theorem t57395_ok : checkTreeNode 12 85 10 [1,0,9,8,0,6,7,4,0,2,3] [] [] t57395 = true := by
  decide +kernel
def t57394 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d2622414834418820c2),(1667,p 0x529418c6),(1667,p 0x18c6)] [])
theorem t57394_ok : checkTreeNode 12 85 10 [1,9,0,8,0,6,7,4,0,2,3] [] [] t57394 = true := by
  decide +kernel
def t57393 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t57393_ok : checkTreeNode 12 85 10 [1,0,0,8,0,6,7,4,0,2,3] [9] [] t57393 = true := by
  decide +kernel
def t57392 : CertTree := (.conflictDup 6 8 8 10)
theorem t57392_ok : checkTreeNode 12 85 10 [1,0,8,0,0,6,7,4,9,2,3] [] [] t57392 = true := by
  decide +kernel
def t57391 : CertTree := (.branch false t94256 [(1,t94257),(3,t94258),(8,t94259)])
theorem t57391_ok : checkTreeNode 12 85 10 [1,0,8,0,9,6,7,4,0,2,3] [] [] t57391 = true := by
  dsimp only [t57391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94256_ok,t94257_ok,t94258_ok,t94259_ok]
  decide +kernel
def t57390 : CertTree := (.conflictDup 2 4 5 8)
theorem t57390_ok : checkTreeNode 12 85 10 [1,0,8,9,0,6,7,4,0,2,3] [] [] t57390 = true := by
  decide +kernel
def t57389 : CertTree := (.conflictDup 1 3 5 8)
theorem t57389_ok : checkTreeNode 12 85 10 [1,9,8,0,0,6,7,4,0,2,3] [] [] t57389 = true := by
  decide +kernel
def t57388 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57388_ok : checkTreeNode 12 85 10 [1,0,8,0,0,6,7,4,0,2,3] [9] [] t57388 = true := by
  decide +kernel
def t57387 : CertTree := (.branch false t94251 [(2,t94252),(3,t94253),(4,t94254),(8,t94255)])
theorem t57387_ok : checkTreeNode 12 85 10 [1,8,0,0,0,6,7,4,0,2,3] [] [] t57387 = true := by
  dsimp only [t57387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94251_ok,t94252_ok,t94253_ok,t94254_ok,t94255_ok]
  decide +kernel
def t57386 : CertTree := (.conflictDup 5 7 8 11)
theorem t57386_ok : checkTreeNode 12 85 10 [1,0,0,0,7,6,8,4,9,2,3] [] [] t57386 = true := by
  decide +kernel
def t57385 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t57385_ok : checkTreeNode 12 85 10 [1,0,0,9,7,6,8,4,0,2,3] [] [] t57385 = true := by
  decide +kernel
def t57384 : CertTree := (.branch false t94247 [(1,t94248),(3,t94249),(8,t94250)])
theorem t57384_ok : checkTreeNode 12 85 10 [1,0,9,0,7,6,8,4,0,2,3] [] [] t57384 = true := by
  dsimp only [t57384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94247_ok,t94248_ok,t94249_ok,t94250_ok]
  decide +kernel
def t57383 : CertTree := (.advance 0 2 t94246)
theorem t57383_ok : checkTreeNode 12 85 10 [1,9,0,0,7,6,8,4,0,2,3] [] [] t57383 = true := by
  dsimp only [t57383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94246_ok]
  decide +kernel
def t57382 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t57382_ok : checkTreeNode 12 85 10 [1,0,0,0,7,6,8,4,0,2,3] [9] [] t57382 = true := by
  decide +kernel
def t57381 : CertTree := (.conflictDup 3 5 7 10)
theorem t57381_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,0,4,9,2,3] [] [] t57381 = true := by
  decide +kernel
def t57380 : CertTree := (.conflictDup 4 6 6 8)
theorem t57380_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,9,4,0,2,3] [] [] t57380 = true := by
  decide +kernel
def t57379 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57379_ok : checkTreeNode 12 85 10 [1,0,9,8,7,6,0,4,0,2,3] [] [] t57379 = true := by
  decide +kernel
def t57378 : CertTree := (.advance 0 2 t94245)
theorem t57378_ok : checkTreeNode 12 85 10 [1,9,0,8,7,6,0,4,0,2,3] [] [] t57378 = true := by
  dsimp only [t57378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94245_ok]
  decide +kernel
def t57377 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t57377_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,0,4,0,2,3] [9] [] t57377 = true := by
  decide +kernel
def t57376 : CertTree := (.conflictDup 4 6 7 9)
theorem t57376_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,0,4,9,2,3] [] [] t57376 = true := by
  decide +kernel
def t57375 : CertTree := (.conflictDup 4 6 6 8)
theorem t57375_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,9,4,0,2,3] [] [] t57375 = true := by
  decide +kernel
def t57374 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57374_ok : checkTreeNode 12 85 10 [1,0,8,9,7,6,0,4,0,2,3] [] [] t57374 = true := by
  decide +kernel
def t57373 : CertTree := (.advance 0 2 t94244)
theorem t57373_ok : checkTreeNode 12 85 10 [1,9,8,0,7,6,0,4,0,2,3] [] [] t57373 = true := by
  dsimp only [t57373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94244_ok]
  decide +kernel
def t57372 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t57372_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,0,4,0,2,3] [9] [] t57372 = true := by
  decide +kernel
def t57371 : CertTree := (.branch false t94239 [(2,t94240),(3,t94241),(6,t94242),(8,t94243)])
theorem t57371_ok : checkTreeNode 12 85 10 [1,8,0,0,7,6,0,4,0,2,3] [] [] t57371 = true := by
  dsimp only [t57371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94239_ok,t94240_ok,t94241_ok,t94242_ok,t94243_ok]
  decide +kernel
def t57370 : CertTree := (.conflictDup 5 7 8 11)
theorem t57370_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,8,4,9,2,3] [] [] t57370 = true := by
  decide +kernel
def t57369 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t57369_ok : checkTreeNode 12 85 10 [1,0,0,7,9,6,8,4,0,2,3] [] [] t57369 = true := by
  decide +kernel
def t57368 : CertTree := (.branch false t94235 [(1,t94236),(4,t94237),(8,t94238)])
theorem t57368_ok : checkTreeNode 12 85 10 [1,0,9,7,0,6,8,4,0,2,3] [] [] t57368 = true := by
  dsimp only [t57368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94235_ok,t94236_ok,t94237_ok,t94238_ok]
  decide +kernel
def t57367 : CertTree := (.advance 0 2 t94234)
theorem t57367_ok : checkTreeNode 12 85 10 [1,9,0,7,0,6,8,4,0,2,3] [] [] t57367 = true := by
  dsimp only [t57367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94234_ok]
  decide +kernel
def t57366 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t57366_ok : checkTreeNode 12 85 10 [1,0,0,7,0,6,8,4,0,2,3] [9] [] t57366 = true := by
  decide +kernel
def t57365 : CertTree := (.conflictDup 4 6 8 11)
theorem t57365_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,0,4,9,2,3] [] [] t57365 = true := by
  decide +kernel
def t57364 : CertTree := (.conflictDup 3 5 5 7)
theorem t57364_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,9,4,0,2,3] [] [] t57364 = true := by
  decide +kernel
def t57363 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57363_ok : checkTreeNode 12 85 10 [1,0,9,7,8,6,0,4,0,2,3] [] [] t57363 = true := by
  decide +kernel
def t57362 : CertTree := (.advance 0 2 t94233)
theorem t57362_ok : checkTreeNode 12 85 10 [1,9,0,7,8,6,0,4,0,2,3] [] [] t57362 = true := by
  dsimp only [t57362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94233_ok]
  decide +kernel
def t57361 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t57361_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,0,4,0,2,3] [9] [] t57361 = true := by
  decide +kernel
def t57360 : CertTree := (.conflictDup 2 4 7 10)
theorem t57360_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,0,4,9,2,3] [] [] t57360 = true := by
  decide +kernel
def t57359 : CertTree := (.conflictDup 2 4 5 7)
theorem t57359_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,9,4,0,2,3] [] [] t57359 = true := by
  decide +kernel
def t57358 : CertTree := (.conflictDup 2 4 4 6)
theorem t57358_ok : checkTreeNode 12 85 10 [1,0,8,7,9,6,0,4,0,2,3] [] [] t57358 = true := by
  decide +kernel
def t57357 : CertTree := (.advance 0 2 t94232)
theorem t57357_ok : checkTreeNode 12 85 10 [1,9,8,7,0,6,0,4,0,2,3] [] [] t57357 = true := by
  dsimp only [t57357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94232_ok]
  decide +kernel
def t57356 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t57356_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,0,4,0,2,3] [9] [] t57356 = true := by
  decide +kernel
def t57355 : CertTree := (.branch false t94227 [(2,t94228),(4,t94229),(6,t94230),(8,t94231)])
theorem t57355_ok : checkTreeNode 12 85 10 [1,8,0,7,0,6,0,4,0,2,3] [] [] t57355 = true := by
  dsimp only [t57355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94227_ok,t94228_ok,t94229_ok,t94230_ok,t94231_ok]
  decide +kernel
def t57354 : CertTree := (.conflictDup 5 7 8 11)
theorem t57354_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,8,4,9,2,3] [] [] t57354 = true := by
  decide +kernel
def t57353 : CertTree := (.branch false t94223 [(1,t94224),(3,t94225),(8,t94226)])
theorem t57353_ok : checkTreeNode 12 85 10 [1,0,7,0,9,6,8,4,0,2,3] [] [] t57353 = true := by
  dsimp only [t57353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94223_ok,t94224_ok,t94225_ok,t94226_ok]
  decide +kernel
def t57352 : CertTree := (.branch false t94219 [(1,t94220),(4,t94221),(8,t94222)])
theorem t57352_ok : checkTreeNode 12 85 10 [1,0,7,9,0,6,8,4,0,2,3] [] [] t57352 = true := by
  dsimp only [t57352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94219_ok,t94220_ok,t94221_ok,t94222_ok]
  decide +kernel
def t57351 : CertTree := (.advance 0 2 t94218)
theorem t57351_ok : checkTreeNode 12 85 10 [1,9,7,0,0,6,8,4,0,2,3] [] [] t57351 = true := by
  dsimp only [t57351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94218_ok]
  decide +kernel
def t57350 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57350_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,8,4,0,2,3] [9] [] t57350 = true := by
  decide +kernel
def t57349 : CertTree := (.conflictDup 4 6 8 11)
theorem t57349_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,0,4,9,2,3] [] [] t57349 = true := by
  decide +kernel
def t57348 : CertTree := (.branch false t94214 [(1,t94215),(3,t94216),(8,t94217)])
theorem t57348_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,9,4,0,2,3] [] [] t57348 = true := by
  dsimp only [t57348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94214_ok,t94215_ok,t94216_ok,t94217_ok]
  decide +kernel
def t57347 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t57347_ok : checkTreeNode 12 85 10 [1,0,7,9,8,6,0,4,0,2,3] [] [] t57347 = true := by
  decide +kernel
def t57346 : CertTree := (.advance 0 2 t94213)
theorem t57346_ok : checkTreeNode 12 85 10 [1,9,7,0,8,6,0,4,0,2,3] [] [] t57346 = true := by
  dsimp only [t57346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94213_ok]
  decide +kernel
def t57345 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t57345_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,0,4,0,2,3] [9] [] t57345 = true := by
  decide +kernel
def t57344 : CertTree := (.conflictDup 2 4 7 10)
theorem t57344_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,0,4,9,2,3] [] [] t57344 = true := by
  decide +kernel
def t57343 : CertTree := (.conflictDup 2 4 5 7)
theorem t57343_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,9,4,0,2,3] [] [] t57343 = true := by
  decide +kernel
def t57342 : CertTree := (.conflictDup 2 4 4 6)
theorem t57342_ok : checkTreeNode 12 85 10 [1,0,7,8,9,6,0,4,0,2,3] [] [] t57342 = true := by
  decide +kernel
def t57341 : CertTree := (.advance 0 2 t94212)
theorem t57341_ok : checkTreeNode 12 85 10 [1,9,7,8,0,6,0,4,0,2,3] [] [] t57341 = true := by
  dsimp only [t57341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94212_ok]
  decide +kernel
def t57340 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t57340_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,0,4,0,2,3] [9] [] t57340 = true := by
  decide +kernel
def t57339 : CertTree := (.branch false t94207 [(3,t94208),(4,t94209),(6,t94210),(8,t94211)])
theorem t57339_ok : checkTreeNode 12 85 10 [1,8,7,0,0,6,0,4,0,2,3] [] [] t57339 = true := by
  dsimp only [t57339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94207_ok,t94208_ok,t94209_ok,t94210_ok,t94211_ok]
  decide +kernel
def t30652 : CertTree := (.branch false t57460 [(2,t57461),(6,t57462),(7,t57463),(8,t57464)])
theorem t30652_ok : checkTreeNode 12 85 9 [1,3,0,5,6,7,0,0,0,8,2] [] [] t30652 = true := by
  dsimp only [t30652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57460_ok,t57461_ok,t57462_ok,t57463_ok,t57464_ok]
  decide +kernel
def t30651 : CertTree := (.branch false t57455 [(2,t57456),(6,t57457),(7,t57458),(9,t57459)])
theorem t30651_ok : checkTreeNode 12 85 9 [1,3,0,5,6,7,0,0,8,0,2] [] [] t30651 = true := by
  dsimp only [t30651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57455_ok,t57456_ok,t57457_ok,t57458_ok,t57459_ok]
  decide +kernel
def t30650 : CertTree := (.branch false t57450 [(2,t57451),(6,t57452),(8,t57453),(9,t57454)])
theorem t30650_ok : checkTreeNode 12 85 9 [1,3,0,5,6,7,0,8,0,0,2] [] [] t30650 = true := by
  dsimp only [t30650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57450_ok,t57451_ok,t57452_ok,t57453_ok,t57454_ok]
  decide +kernel
def t30649 : CertTree := (.branch false t57445 [(2,t57446),(7,t57447),(8,t57448),(9,t57449)])
theorem t30649_ok : checkTreeNode 12 85 9 [1,3,0,5,6,7,8,0,0,0,2] [] [] t30649 = true := by
  dsimp only [t30649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57445_ok,t57446_ok,t57447_ok,t57448_ok,t57449_ok]
  decide +kernel
def t30648 : CertTree := (.conflictDup 2 4 4 6)
theorem t30648_ok : checkTreeNode 12 85 9 [1,3,8,5,6,7,0,0,0,0,2] [] [] t30648 = true := by
  decide +kernel
def t30647 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t30647_ok : checkTreeNode 12 85 9 [1,3,0,5,6,7,0,0,0,0,2] [8] [] t30647 = true := by
  decide +kernel
def t30618 : CertTree := (.conflictDup 5 7 8 11)
theorem t30618_ok : checkTreeNode 12 85 9 [1,0,0,0,0,6,7,4,8,2,3] [] [] t30618 = true := by
  decide +kernel
def t30617 : CertTree := (.branch false t57398 [(1,t57399),(2,t57400),(3,t57401),(8,t57402)])
theorem t30617_ok : checkTreeNode 12 85 9 [1,0,0,0,8,6,7,4,0,2,3] [] [] t30617 = true := by
  dsimp only [t30617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57398_ok,t57399_ok,t57400_ok,t57401_ok,t57402_ok]
  decide +kernel
def t30616 : CertTree := (.branch false t57393 [(1,t57394),(2,t57395),(4,t57396),(8,t57397)])
theorem t30616_ok : checkTreeNode 12 85 9 [1,0,0,8,0,6,7,4,0,2,3] [] [] t30616 = true := by
  dsimp only [t30616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57393_ok,t57394_ok,t57395_ok,t57396_ok,t57397_ok]
  decide +kernel
def t30615 : CertTree := (.branch false t57388 [(1,t57389),(3,t57390),(4,t57391),(8,t57392)])
theorem t30615_ok : checkTreeNode 12 85 9 [1,0,8,0,0,6,7,4,0,2,3] [] [] t30615 = true := by
  dsimp only [t30615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57388_ok,t57389_ok,t57390_ok,t57391_ok,t57392_ok]
  decide +kernel
def t30614 : CertTree := (.advance 0 2 t57387)
theorem t30614_ok : checkTreeNode 12 85 9 [1,8,0,0,0,6,7,4,0,2,3] [] [] t30614 = true := by
  dsimp only [t30614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57387_ok]
  decide +kernel
def t30613 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t30613_ok : checkTreeNode 12 85 9 [1,0,0,0,0,6,7,4,0,2,3] [8] [] t30613 = true := by
  decide +kernel
def t30612 : CertTree := (.conflictDup 4 6 8 11)
theorem t30612_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,0,4,8,2,3] [] [] t30612 = true := by
  decide +kernel
def t30611 : CertTree := (.branch false t57382 [(1,t57383),(2,t57384),(3,t57385),(8,t57386)])
theorem t30611_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,8,4,0,2,3] [] [] t30611 = true := by
  dsimp only [t30611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57382_ok,t57383_ok,t57384_ok,t57385_ok,t57386_ok]
  decide +kernel
def t30610 : CertTree := (.branch false t57377 [(1,t57378),(2,t57379),(6,t57380),(8,t57381)])
theorem t30610_ok : checkTreeNode 12 85 9 [1,0,0,8,7,6,0,4,0,2,3] [] [] t30610 = true := by
  dsimp only [t30610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57377_ok,t57378_ok,t57379_ok,t57380_ok,t57381_ok]
  decide +kernel
def t30609 : CertTree := (.branch false t57372 [(1,t57373),(3,t57374),(6,t57375),(8,t57376)])
theorem t30609_ok : checkTreeNode 12 85 9 [1,0,8,0,7,6,0,4,0,2,3] [] [] t30609 = true := by
  dsimp only [t30609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57372_ok,t57373_ok,t57374_ok,t57375_ok,t57376_ok]
  decide +kernel
def t30608 : CertTree := (.advance 0 2 t57371)
theorem t30608_ok : checkTreeNode 12 85 9 [1,8,0,0,7,6,0,4,0,2,3] [] [] t30608 = true := by
  dsimp only [t30608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57371_ok]
  decide +kernel
def t30607 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t30607_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,0,4,0,2,3] [8] [] t30607 = true := by
  decide +kernel
def t30606 : CertTree := (.dual 10000 [(556,p 0x2641cc3c62904922082),(555,p 0x2241cc3c62904922082),(556,p 0x2241cc34629048e1882),(555,p 0x2239cc34629048a1082)] [])
theorem t30606_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,0,4,8,2,3] [] [] t30606 = true := by
  decide +kernel
def t30605 : CertTree := (.branch false t57366 [(1,t57367),(2,t57368),(4,t57369),(8,t57370)])
theorem t30605_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,8,4,0,2,3] [] [] t30605 = true := by
  dsimp only [t30605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57366_ok,t57367_ok,t57368_ok,t57369_ok,t57370_ok]
  decide +kernel
def t30604 : CertTree := (.branch false t57361 [(1,t57362),(2,t57363),(6,t57364),(8,t57365)])
theorem t30604_ok : checkTreeNode 12 85 9 [1,0,0,7,8,6,0,4,0,2,3] [] [] t30604 = true := by
  dsimp only [t30604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57361_ok,t57362_ok,t57363_ok,t57364_ok,t57365_ok]
  decide +kernel
def t30603 : CertTree := (.branch false t57356 [(1,t57357),(4,t57358),(6,t57359),(8,t57360)])
theorem t30603_ok : checkTreeNode 12 85 9 [1,0,8,7,0,6,0,4,0,2,3] [] [] t30603 = true := by
  dsimp only [t30603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57356_ok,t57357_ok,t57358_ok,t57359_ok,t57360_ok]
  decide +kernel
def t30602 : CertTree := (.advance 0 2 t57355)
theorem t30602_ok : checkTreeNode 12 85 9 [1,8,0,7,0,6,0,4,0,2,3] [] [] t30602 = true := by
  dsimp only [t30602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57355_ok]
  decide +kernel
def t30601 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t30601_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,0,4,0,2,3] [8] [] t30601 = true := by
  decide +kernel
def t30600 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t30600_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,0,4,8,2,3] [] [] t30600 = true := by
  decide +kernel
def t30599 : CertTree := (.branch false t57350 [(1,t57351),(3,t57352),(4,t57353),(8,t57354)])
theorem t30599_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,8,4,0,2,3] [] [] t30599 = true := by
  dsimp only [t30599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57350_ok,t57351_ok,t57352_ok,t57353_ok,t57354_ok]
  decide +kernel
def t30598 : CertTree := (.branch false t57345 [(1,t57346),(3,t57347),(6,t57348),(8,t57349)])
theorem t30598_ok : checkTreeNode 12 85 9 [1,0,7,0,8,6,0,4,0,2,3] [] [] t30598 = true := by
  dsimp only [t30598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57345_ok,t57346_ok,t57347_ok,t57348_ok,t57349_ok]
  decide +kernel
def t30597 : CertTree := (.branch false t57340 [(1,t57341),(4,t57342),(6,t57343),(8,t57344)])
theorem t30597_ok : checkTreeNode 12 85 9 [1,0,7,8,0,6,0,4,0,2,3] [] [] t30597 = true := by
  dsimp only [t30597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57340_ok,t57341_ok,t57342_ok,t57343_ok,t57344_ok]
  decide +kernel
def t30596 : CertTree := (.advance 0 2 t57339)
theorem t30596_ok : checkTreeNode 12 85 9 [1,8,7,0,0,6,0,4,0,2,3] [] [] t30596 = true := by
  dsimp only [t30596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57339_ok]
  decide +kernel
def t30595 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t30595_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,0,4,0,2,3] [8] [] t30595 = true := by
  decide +kernel
def t15437 : CertTree := (.branch false t30647 [(2,t30648),(6,t30649),(7,t30650),(8,t30651),(9,t30652)])
theorem t15437_ok : checkTreeNode 12 85 8 [1,3,0,5,6,7,0,0,0,0,2] [] [] t15437 = true := by
  dsimp only [t15437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30647_ok,t30648_ok,t30649_ok,t30650_ok,t30651_ok,t30652_ok]
  decide +kernel
def t15436 : CertTree := (.conflictDup 0 3 3 5)
theorem t15436_ok : checkTreeNode 12 85 8 [1,3,7,5,6,0,0,0,0,0,2] [] [] t15436 = true := by
  decide +kernel
def t15435 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t15435_ok : checkTreeNode 12 85 8 [1,3,0,5,6,0,0,0,0,0,2] [7] [] t15435 = true := by
  decide +kernel
def t15406 : CertTree := (.dual 10001 [(234,p 0x5cb39879e6922082),(351,p 0x54739879a5922082),(351,p 0x4c739879a58e1882),(204,p 0x4c739879a48e1882),(410,p 0x3c739869648e1882),(146,p 0x3c739869648a1082),(29,p 0x3c739869638a1082),(1140,p 0x739c59238a1082)] [])
theorem t15406_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,0,4,7,2,3] [] [] t15406 = true := by
  decide +kernel
def t15405 : CertTree := (.branch false t30613 [(1,t30614),(2,t30615),(3,t30616),(4,t30617),(8,t30618)])
theorem t15405_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,7,4,0,2,3] [] [] t15405 = true := by
  dsimp only [t15405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30613_ok,t30614_ok,t30615_ok,t30616_ok,t30617_ok,t30618_ok]
  decide +kernel
def t15404 : CertTree := (.branch false t30607 [(1,t30608),(2,t30609),(3,t30610),(6,t30611),(8,t30612)])
theorem t15404_ok : checkTreeNode 12 85 8 [1,0,0,0,7,6,0,4,0,2,3] [] [] t15404 = true := by
  dsimp only [t15404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30607_ok,t30608_ok,t30609_ok,t30610_ok,t30611_ok,t30612_ok]
  decide +kernel
def t15403 : CertTree := (.branch false t30601 [(1,t30602),(2,t30603),(4,t30604),(6,t30605),(8,t30606)])
theorem t15403_ok : checkTreeNode 12 85 8 [1,0,0,7,0,6,0,4,0,2,3] [] [] t15403 = true := by
  dsimp only [t15403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30601_ok,t30602_ok,t30603_ok,t30604_ok,t30605_ok,t30606_ok]
  decide +kernel
def t15402 : CertTree := (.branch false t30595 [(1,t30596),(3,t30597),(4,t30598),(6,t30599),(8,t30600)])
theorem t15402_ok : checkTreeNode 12 85 8 [1,0,7,0,0,6,0,4,0,2,3] [] [] t15402 = true := by
  dsimp only [t15402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30595_ok,t30596_ok,t30597_ok,t30598_ok,t30599_ok,t30600_ok]
  decide +kernel
end Pure12L85
