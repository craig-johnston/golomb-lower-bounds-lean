import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210690 : CertTree := (.conflictDup 0 3 7 11)
theorem t210690_ok : checkTreeNode 12 85 17 [1,5,16,4,8,15,11,3,10,7,2] [] [] t210690 = true := by
  decide +kernel
def t210689 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210689_ok : checkTreeNode 12 85 17 [1,5,0,4,8,15,11,3,10,7,2] [16] [] t210689 = true := by
  decide +kernel
def t209632 : CertTree := (.branch false t210689 [(2,t210690)])
theorem t209632_ok : checkTreeNode 12 85 16 [1,5,0,4,8,15,11,3,10,7,2] [] [] t209632 = true := by
  dsimp only [t209632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210689_ok,t210690_ok]
  decide +kernel
def t209631 : CertTree := (.conflictDup 2 4 8 11)
theorem t209631_ok : checkTreeNode 12 85 16 [1,5,15,4,8,0,11,3,10,7,2] [] [] t209631 = true := by
  decide +kernel
def t209630 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209630_ok : checkTreeNode 12 85 16 [1,5,0,4,8,0,11,3,10,7,2] [15] [] t209630 = true := by
  decide +kernel
def t209629 : CertTree := (.conflictDup 4 6 7 11)
theorem t209629_ok : checkTreeNode 12 85 16 [1,5,0,4,8,15,10,3,11,7,2] [] [] t209629 = true := by
  decide +kernel
def t209628 : CertTree := (.conflictDup 1 3 8 11)
theorem t209628_ok : checkTreeNode 12 85 16 [1,5,15,4,8,0,10,3,11,7,2] [] [] t209628 = true := by
  decide +kernel
def t209627 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209627_ok : checkTreeNode 12 85 16 [1,5,0,4,8,0,10,3,11,7,2] [15] [] t209627 = true := by
  decide +kernel
def t206005 : CertTree := (.branch false t209630 [(2,t209631),(5,t209632)])
theorem t206005_ok : checkTreeNode 12 85 15 [1,5,0,4,8,0,11,3,10,7,2] [] [] t206005 = true := by
  dsimp only [t206005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209630_ok,t209631_ok,t209632_ok]
  decide +kernel
def t206004 : CertTree := (.branch false t209627 [(2,t209628),(5,t209629)])
theorem t206004_ok : checkTreeNode 12 85 15 [1,5,0,4,8,0,10,3,11,7,2] [] [] t206004 = true := by
  dsimp only [t206004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209627_ok,t209628_ok,t209629_ok]
  decide +kernel
def t206003 : CertTree := (.conflictDup 3 6 8 11)
theorem t206003_ok : checkTreeNode 12 85 15 [1,5,0,4,8,11,10,3,14,7,2] [] [] t206003 = true := by
  decide +kernel
def t206002 : CertTree := (.conflictDup 0 4 5 8)
theorem t206002_ok : checkTreeNode 12 85 15 [1,5,14,4,8,11,10,3,0,7,2] [] [] t206002 = true := by
  decide +kernel
def t206001 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206001_ok : checkTreeNode 12 85 15 [1,5,0,4,8,11,10,3,0,7,2] [14] [] t206001 = true := by
  decide +kernel
def t206000 : CertTree := (.conflictDup 3 6 6 9)
theorem t206000_ok : checkTreeNode 12 85 15 [1,5,0,4,7,14,13,3,9,8,2] [] [] t206000 = true := by
  decide +kernel
def t205999 : CertTree := (.conflictDup 1 3 8 11)
theorem t205999_ok : checkTreeNode 12 85 15 [1,5,14,4,7,0,13,3,9,8,2] [] [] t205999 = true := by
  decide +kernel
def t205998 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205998_ok : checkTreeNode 12 85 15 [1,5,0,4,7,0,13,3,9,8,2] [14] [] t205998 = true := by
  decide +kernel
def t196308 : CertTree := (.conflictDup 4 6 8 11)
theorem t196308_ok : checkTreeNode 12 85 14 [1,5,0,4,12,10,8,3,13,7,2] [] [] t196308 = true := by
  decide +kernel
def t196307 : CertTree := (.conflictDup 1 3 5 7)
theorem t196307_ok : checkTreeNode 12 85 14 [1,5,13,4,12,10,8,3,0,7,2] [] [] t196307 = true := by
  decide +kernel
def t196306 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196306_ok : checkTreeNode 12 85 14 [1,5,0,4,12,10,8,3,0,7,2] [13] [] t196306 = true := by
  decide +kernel
def t196305 : CertTree := (.conflictDup 5 7 8 11)
theorem t196305_ok : checkTreeNode 12 85 14 [1,5,0,4,10,13,8,3,12,7,2] [] [] t196305 = true := by
  decide +kernel
def t196304 : CertTree := (.conflictDup 0 3 8 10)
theorem t196304_ok : checkTreeNode 12 85 14 [1,5,13,4,10,0,8,3,12,7,2] [] [] t196304 = true := by
  decide +kernel
def t196303 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196303_ok : checkTreeNode 12 85 14 [1,5,0,4,10,0,8,3,12,7,2] [13] [] t196303 = true := by
  decide +kernel
def t196302 : CertTree := (.conflictDup 4 6 8 11)
theorem t196302_ok : checkTreeNode 12 85 14 [1,5,0,4,10,12,8,3,13,7,2] [] [] t196302 = true := by
  decide +kernel
def t196301 : CertTree := (.conflictDup 0 4 5 8)
theorem t196301_ok : checkTreeNode 12 85 14 [1,5,13,4,10,12,8,3,0,7,2] [] [] t196301 = true := by
  decide +kernel
def t196300 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196300_ok : checkTreeNode 12 85 14 [1,5,0,4,10,12,8,3,0,7,2] [13] [] t196300 = true := by
  decide +kernel
def t196299 : CertTree := (.conflictDup 0 4 8 11)
theorem t196299_ok : checkTreeNode 12 85 14 [1,5,12,4,10,0,8,3,13,7,2] [] [] t196299 = true := by
  decide +kernel
def t196298 : CertTree := (.conflictDup 1 4 5 7)
theorem t196298_ok : checkTreeNode 12 85 14 [1,5,12,4,10,13,8,3,0,7,2] [] [] t196298 = true := by
  decide +kernel
def t196297 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196297_ok : checkTreeNode 12 85 14 [1,5,12,4,10,0,8,3,0,7,2] [13] [] t196297 = true := by
  decide +kernel
def t196296 : CertTree := (.advance 6 8 t206005)
theorem t196296_ok : checkTreeNode 12 85 14 [1,5,0,4,8,0,11,3,10,7,2] [] [] t196296 = true := by
  dsimp only [t196296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206005_ok]
  decide +kernel
def t196295 : CertTree := (.advance 7 9 t206004)
theorem t196295_ok : checkTreeNode 12 85 14 [1,5,0,4,8,0,10,3,11,7,2] [] [] t196295 = true := by
  dsimp only [t196295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206004_ok]
  decide +kernel
def t196294 : CertTree := (.branch false t206001 [(2,t206002),(8,t206003)])
theorem t196294_ok : checkTreeNode 12 85 14 [1,5,0,4,8,11,10,3,0,7,2] [] [] t196294 = true := by
  dsimp only [t196294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206001_ok,t206002_ok,t206003_ok]
  decide +kernel
def t196293 : CertTree := (.conflictDup 3 6 8 11)
theorem t196293_ok : checkTreeNode 12 85 14 [1,5,0,4,8,10,11,3,13,7,2] [] [] t196293 = true := by
  decide +kernel
def t196292 : CertTree := (.conflictDup 1 3 4 6)
theorem t196292_ok : checkTreeNode 12 85 14 [1,5,13,4,8,10,11,3,0,7,2] [] [] t196292 = true := by
  decide +kernel
def t196291 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196291_ok : checkTreeNode 12 85 14 [1,5,0,4,8,10,11,3,0,7,2] [13] [] t196291 = true := by
  decide +kernel
def t196290 : CertTree := (.branch false t205998 [(2,t205999),(5,t206000)])
theorem t196290_ok : checkTreeNode 12 85 14 [1,5,0,4,7,0,13,3,9,8,2] [] [] t196290 = true := by
  dsimp only [t196290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205998_ok,t205999_ok,t206000_ok]
  decide +kernel
def t196289 : CertTree := (.conflictDup 4 6 7 10)
theorem t196289_ok : checkTreeNode 12 85 14 [1,5,0,4,7,13,0,3,9,8,2] [] [] t196289 = true := by
  decide +kernel
def t196288 : CertTree := (.conflictDup 0 3 8 11)
theorem t196288_ok : checkTreeNode 12 85 14 [1,5,13,4,7,0,0,3,9,8,2] [] [] t196288 = true := by
  decide +kernel
def t196287 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t196287_ok : checkTreeNode 12 85 14 [1,5,0,4,7,0,0,3,9,8,2] [13] [] t196287 = true := by
  decide +kernel
def t176092 : CertTree := (.conflictDup 5 8 8 11)
theorem t176092_ok : checkTreeNode 12 85 13 [1,5,0,4,0,10,8,3,12,7,2] [] [] t176092 = true := by
  decide +kernel
def t176091 : CertTree := (.branch false t196306 [(2,t196307),(8,t196308)])
theorem t176091_ok : checkTreeNode 12 85 13 [1,5,0,4,12,10,8,3,0,7,2] [] [] t176091 = true := by
  dsimp only [t176091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196306_ok,t196307_ok,t196308_ok]
  decide +kernel
def t176090 : CertTree := (.conflictDup 1 4 5 8)
theorem t176090_ok : checkTreeNode 12 85 13 [1,5,12,4,0,10,8,3,0,7,2] [] [] t176090 = true := by
  decide +kernel
def t176089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176089_ok : checkTreeNode 12 85 13 [1,5,0,4,0,10,8,3,0,7,2] [12] [] t176089 = true := by
  decide +kernel
def t176088 : CertTree := (.branch false t196303 [(2,t196304),(5,t196305)])
theorem t176088_ok : checkTreeNode 12 85 13 [1,5,0,4,10,0,8,3,12,7,2] [] [] t176088 = true := by
  dsimp only [t176088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196303_ok,t196304_ok,t196305_ok]
  decide +kernel
def t176087 : CertTree := (.branch false t196300 [(2,t196301),(8,t196302)])
theorem t176087_ok : checkTreeNode 12 85 13 [1,5,0,4,10,12,8,3,0,7,2] [] [] t176087 = true := by
  dsimp only [t176087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196300_ok,t196301_ok,t196302_ok]
  decide +kernel
def t176086 : CertTree := (.branch false t196297 [(5,t196298),(8,t196299)])
theorem t176086_ok : checkTreeNode 12 85 13 [1,5,12,4,10,0,8,3,0,7,2] [] [] t176086 = true := by
  dsimp only [t176086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196297_ok,t196298_ok,t196299_ok]
  decide +kernel
def t176085 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176085_ok : checkTreeNode 12 85 13 [1,5,0,4,10,0,8,3,0,7,2] [12] [] t176085 = true := by
  decide +kernel
def t176084 : CertTree := (.conflictDup 1 4 8 10)
theorem t176084_ok : checkTreeNode 12 85 13 [1,5,10,4,0,0,8,3,12,7,2] [] [] t176084 = true := by
  decide +kernel
def t176083 : CertTree := (.conflictDup 0 4 5 7)
theorem t176083_ok : checkTreeNode 12 85 13 [1,5,10,4,0,12,8,3,0,7,2] [] [] t176083 = true := by
  decide +kernel
def t176082 : CertTree := (.conflictDup 0 3 3 5)
theorem t176082_ok : checkTreeNode 12 85 13 [1,5,10,4,12,0,8,3,0,7,2] [] [] t176082 = true := by
  decide +kernel
def t176081 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176081_ok : checkTreeNode 12 85 13 [1,5,10,4,0,0,8,3,0,7,2] [12] [] t176081 = true := by
  decide +kernel
def t176080 : CertTree := (.conflictDup 5 8 8 11)
theorem t176080_ok : checkTreeNode 12 85 13 [1,5,0,4,11,8,10,3,12,7,2] [] [] t176080 = true := by
  decide +kernel
def t176079 : CertTree := (.conflictDup 1 4 5 8)
theorem t176079_ok : checkTreeNode 12 85 13 [1,5,12,4,11,8,10,3,0,7,2] [] [] t176079 = true := by
  decide +kernel
def t176078 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176078_ok : checkTreeNode 12 85 13 [1,5,0,4,11,8,10,3,0,7,2] [12] [] t176078 = true := by
  decide +kernel
def t176077 : CertTree := (.advance 7 9 t196296)
theorem t176077_ok : checkTreeNode 12 85 13 [1,5,0,4,8,0,11,3,10,7,2] [] [] t176077 = true := by
  dsimp only [t176077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196296_ok]
  decide +kernel
def t176076 : CertTree := (.advance 6 8 t196295)
theorem t176076_ok : checkTreeNode 12 85 13 [1,5,0,4,8,0,10,3,11,7,2] [] [] t176076 = true := by
  dsimp only [t176076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196295_ok]
  decide +kernel
def t176075 : CertTree := (.advance 6 8 t196294)
theorem t176075_ok : checkTreeNode 12 85 13 [1,5,0,4,8,11,10,3,0,7,2] [] [] t176075 = true := by
  dsimp only [t176075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196294_ok]
  decide +kernel
def t176074 : CertTree := (.branch false t196291 [(2,t196292),(8,t196293)])
theorem t176074_ok : checkTreeNode 12 85 13 [1,5,0,4,8,10,11,3,0,7,2] [] [] t176074 = true := by
  dsimp only [t176074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196291_ok,t196292_ok,t196293_ok]
  decide +kernel
def t176073 : CertTree := (.conflictDup 5 7 7 9)
theorem t176073_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,7,3,12,9,2] [] [] t176073 = true := by
  decide +kernel
def t176072 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t176072_ok : checkTreeNode 12 85 13 [1,5,0,4,12,8,7,3,0,9,2] [] [] t176072 = true := by
  decide +kernel
def t176071 : CertTree := (.conflictDup 0 3 5 8)
theorem t176071_ok : checkTreeNode 12 85 13 [1,5,12,4,0,8,7,3,0,9,2] [] [] t176071 = true := by
  decide +kernel
def t176070 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176070_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,7,3,0,9,2] [12] [] t176070 = true := by
  decide +kernel
def t176069 : CertTree := (.conflictDup 5 7 8 10)
theorem t176069_ok : checkTreeNode 12 85 13 [1,5,0,4,9,7,12,3,11,8,2] [] [] t176069 = true := by
  decide +kernel
def t176068 : CertTree := (.conflictDup 1 4 8 11)
theorem t176068_ok : checkTreeNode 12 85 13 [1,5,12,4,9,7,0,3,11,8,2] [] [] t176068 = true := by
  decide +kernel
def t176067 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176067_ok : checkTreeNode 12 85 13 [1,5,0,4,9,7,0,3,11,8,2] [12] [] t176067 = true := by
  decide +kernel
def t176066 : CertTree := (.branch false t196287 [(2,t196288),(5,t196289),(6,t196290)])
theorem t176066_ok : checkTreeNode 12 85 13 [1,5,0,4,7,0,0,3,9,8,2] [] [] t176066 = true := by
  dsimp only [t176066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196287_ok,t196288_ok,t196289_ok,t196290_ok]
  decide +kernel
def t176065 : CertTree := (.conflictDup 3 6 8 10)
theorem t176065_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,0,3,12,8,2] [] [] t176065 = true := by
  decide +kernel
def t176064 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t176064_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,12,3,0,8,2] [] [] t176064 = true := by
  decide +kernel
def t176063 : CertTree := (.conflictDup 2 4 4 6)
theorem t176063_ok : checkTreeNode 12 85 13 [1,5,12,4,7,9,0,3,0,8,2] [] [] t176063 = true := by
  decide +kernel
def t176062 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176062_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,0,3,0,8,2] [12] [] t176062 = true := by
  decide +kernel
def t142596 : CertTree := (.branch false t176089 [(2,t176090),(4,t176091),(8,t176092)])
theorem t142596_ok : checkTreeNode 12 85 12 [1,5,0,4,0,10,8,3,0,7,2] [] [] t142596 = true := by
  dsimp only [t142596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176089_ok,t176090_ok,t176091_ok,t176092_ok]
  decide +kernel
def t142595 : CertTree := (.branch false t176085 [(2,t176086),(5,t176087),(8,t176088)])
theorem t142595_ok : checkTreeNode 12 85 12 [1,5,0,4,10,0,8,3,0,7,2] [] [] t142595 = true := by
  dsimp only [t142595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176085_ok,t176086_ok,t176087_ok,t176088_ok]
  decide +kernel
def t142594 : CertTree := (.branch false t176081 [(4,t176082),(5,t176083),(8,t176084)])
theorem t142594_ok : checkTreeNode 12 85 12 [1,5,10,4,0,0,8,3,0,7,2] [] [] t142594 = true := by
  dsimp only [t142594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176081_ok,t176082_ok,t176083_ok,t176084_ok]
  decide +kernel
def t142593 : CertTree := (.conflictDup 5 7 8 11)
theorem t142593_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,11,3,10,7,2] [] [] t142593 = true := by
  decide +kernel
def t142592 : CertTree := (.conflictDup 4 6 8 11)
theorem t142592_ok : checkTreeNode 12 85 12 [1,5,0,4,11,8,0,3,10,7,2] [] [] t142592 = true := by
  decide +kernel
def t142591 : CertTree := (.conflictDup 0 3 8 10)
theorem t142591_ok : checkTreeNode 12 85 12 [1,5,11,4,0,8,0,3,10,7,2] [] [] t142591 = true := by
  decide +kernel
def t142590 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142590_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,0,3,10,7,2] [11] [] t142590 = true := by
  decide +kernel
def t142589 : CertTree := (.conflictDup 5 7 8 10)
theorem t142589_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,10,3,11,7,2] [] [] t142589 = true := by
  decide +kernel
def t142588 : CertTree := (.branch false t176078 [(2,t176079),(8,t176080)])
theorem t142588_ok : checkTreeNode 12 85 12 [1,5,0,4,11,8,10,3,0,7,2] [] [] t142588 = true := by
  dsimp only [t142588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176078_ok,t176079_ok,t176080_ok]
  decide +kernel
def t142587 : CertTree := (.conflictDup 0 4 5 8)
theorem t142587_ok : checkTreeNode 12 85 12 [1,5,11,4,0,8,10,3,0,7,2] [] [] t142587 = true := by
  decide +kernel
def t142586 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142586_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,10,3,0,7,2] [11] [] t142586 = true := by
  decide +kernel
def t142585 : CertTree := (.conflictDup 4 6 8 10)
theorem t142585_ok : checkTreeNode 12 85 12 [1,5,0,4,10,8,0,3,11,7,2] [] [] t142585 = true := by
  decide +kernel
def t142584 : CertTree := (.conflictDup 3 5 6 8)
theorem t142584_ok : checkTreeNode 12 85 12 [1,5,0,4,10,8,11,3,0,7,2] [] [] t142584 = true := by
  decide +kernel
def t142583 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142583_ok : checkTreeNode 12 85 12 [1,5,11,4,10,8,0,3,0,7,2] [] [] t142583 = true := by
  decide +kernel
def t142582 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142582_ok : checkTreeNode 12 85 12 [1,5,0,4,10,8,0,3,0,7,2] [11] [] t142582 = true := by
  decide +kernel
def t142581 : CertTree := (.conflictDup 0 4 8 11)
theorem t142581_ok : checkTreeNode 12 85 12 [1,5,10,4,0,8,0,3,11,7,2] [] [] t142581 = true := by
  decide +kernel
def t142580 : CertTree := (.conflictDup 2 4 6 8)
theorem t142580_ok : checkTreeNode 12 85 12 [1,5,10,4,0,8,11,3,0,7,2] [] [] t142580 = true := by
  decide +kernel
def t142579 : CertTree := (.conflictDup 1 4 4 6)
theorem t142579_ok : checkTreeNode 12 85 12 [1,5,10,4,11,8,0,3,0,7,2] [] [] t142579 = true := by
  decide +kernel
def t142578 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142578_ok : checkTreeNode 12 85 12 [1,5,10,4,0,8,0,3,0,7,2] [11] [] t142578 = true := by
  decide +kernel
def t142577 : CertTree := (.advance 3 5 t176077)
theorem t142577_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,11,3,10,7,2] [] [] t142577 = true := by
  dsimp only [t142577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176077_ok]
  decide +kernel
def t142576 : CertTree := (.conflictDup 4 6 8 11)
theorem t142576_ok : checkTreeNode 12 85 12 [1,5,0,4,8,11,0,3,10,7,2] [] [] t142576 = true := by
  decide +kernel
def t142575 : CertTree := (.conflictDup 0 3 8 10)
theorem t142575_ok : checkTreeNode 12 85 12 [1,5,11,4,8,0,0,3,10,7,2] [] [] t142575 = true := by
  decide +kernel
def t142574 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142574_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,0,3,10,7,2] [11] [] t142574 = true := by
  decide +kernel
def t142573 : CertTree := (.advance 3 5 t176076)
theorem t142573_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,10,3,11,7,2] [] [] t142573 = true := by
  dsimp only [t142573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176076_ok]
  decide +kernel
def t142572 : CertTree := (.advance 3 5 t176075)
theorem t142572_ok : checkTreeNode 12 85 12 [1,5,0,4,8,11,10,3,0,7,2] [] [] t142572 = true := by
  dsimp only [t142572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176075_ok]
  decide +kernel
def t142571 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t142571_ok : checkTreeNode 12 85 12 [1,5,11,4,8,0,10,3,0,7,2] [] [] t142571 = true := by
  decide +kernel
def t142570 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142570_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,10,3,0,7,2] [11] [] t142570 = true := by
  decide +kernel
def t142569 : CertTree := (.conflictDup 4 6 8 10)
theorem t142569_ok : checkTreeNode 12 85 12 [1,5,0,4,8,10,0,3,11,7,2] [] [] t142569 = true := by
  decide +kernel
def t142568 : CertTree := (.advance 3 5 t176074)
theorem t142568_ok : checkTreeNode 12 85 12 [1,5,0,4,8,10,11,3,0,7,2] [] [] t142568 = true := by
  dsimp only [t142568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176074_ok]
  decide +kernel
def t142567 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142567_ok : checkTreeNode 12 85 12 [1,5,11,4,8,10,0,3,0,7,2] [] [] t142567 = true := by
  decide +kernel
def t142566 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142566_ok : checkTreeNode 12 85 12 [1,5,0,4,8,10,0,3,0,7,2] [11] [] t142566 = true := by
  decide +kernel
def t142565 : CertTree := (.conflictDup 3 5 9 11)
theorem t142565_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,0,3,7,11,2] [] [] t142565 = true := by
  decide +kernel
def t142564 : CertTree := (.conflictDup 3 6 6 9)
theorem t142564_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,11,3,7,0,2] [] [] t142564 = true := by
  decide +kernel
def t142563 : CertTree := (.conflictDup 0 3 4 6)
theorem t142563_ok : checkTreeNode 12 85 12 [1,5,11,4,9,8,0,3,7,0,2] [] [] t142563 = true := by
  decide +kernel
def t142562 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142562_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,0,3,7,0,2] [11] [] t142562 = true := by
  decide +kernel
def t142561 : CertTree := (.conflictDup 3 6 7 10)
theorem t142561_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,0,3,7,11,2] [] [] t142561 = true := by
  decide +kernel
def t142560 : CertTree := (.conflictDup 3 6 6 9)
theorem t142560_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,11,3,7,0,2] [] [] t142560 = true := by
  decide +kernel
def t142559 : CertTree := (.conflictDup 0 3 4 6)
theorem t142559_ok : checkTreeNode 12 85 12 [1,5,11,4,8,9,0,3,7,0,2] [] [] t142559 = true := by
  decide +kernel
def t142558 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142558_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,0,3,7,0,2] [11] [] t142558 = true := by
  decide +kernel
def t142557 : CertTree := (.branch false t176070 [(2,t176071),(4,t176072),(8,t176073)])
theorem t142557_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,7,3,0,9,2] [] [] t142557 = true := by
  dsimp only [t142557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176070_ok,t176071_ok,t176072_ok,t176073_ok]
  decide +kernel
def t142556 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t142556_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,11,3,9,8,2] [] [] t142556 = true := by
  decide +kernel
def t142555 : CertTree := (.conflictDup 3 6 7 11)
theorem t142555_ok : checkTreeNode 12 85 12 [1,5,0,4,11,7,0,3,9,8,2] [] [] t142555 = true := by
  decide +kernel
def t142554 : CertTree := (.conflictDup 0 3 8 10)
theorem t142554_ok : checkTreeNode 12 85 12 [1,5,11,4,0,7,0,3,9,8,2] [] [] t142554 = true := by
  decide +kernel
def t142553 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142553_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,0,3,9,8,2] [11] [] t142553 = true := by
  decide +kernel
def t142552 : CertTree := (.conflictDup 5 8 8 10)
theorem t142552_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,9,3,11,8,2] [] [] t142552 = true := by
  decide +kernel
def t142551 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t142551_ok : checkTreeNode 12 85 12 [1,5,0,4,11,7,9,3,0,8,2] [] [] t142551 = true := by
  decide +kernel
def t142550 : CertTree := (.conflictDup 1 3 5 7)
theorem t142550_ok : checkTreeNode 12 85 12 [1,5,11,4,0,7,9,3,0,8,2] [] [] t142550 = true := by
  decide +kernel
def t142549 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142549_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,9,3,0,8,2] [11] [] t142549 = true := by
  decide +kernel
def t142548 : CertTree := (.branch false t176067 [(2,t176068),(6,t176069)])
theorem t142548_ok : checkTreeNode 12 85 12 [1,5,0,4,9,7,0,3,11,8,2] [] [] t142548 = true := by
  dsimp only [t142548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176067_ok,t176068_ok,t176069_ok]
  decide +kernel
def t142547 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t142547_ok : checkTreeNode 12 85 12 [1,5,0,4,9,7,11,3,0,8,2] [] [] t142547 = true := by
  decide +kernel
def t142546 : CertTree := (.conflictDup 1 3 4 6)
theorem t142546_ok : checkTreeNode 12 85 12 [1,5,11,4,9,7,0,3,0,8,2] [] [] t142546 = true := by
  decide +kernel
def t142545 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142545_ok : checkTreeNode 12 85 12 [1,5,0,4,9,7,0,3,0,8,2] [11] [] t142545 = true := by
  decide +kernel
def t142544 : CertTree := (.advance 7 9 t176066)
theorem t142544_ok : checkTreeNode 12 85 12 [1,5,0,4,7,0,0,3,9,8,2] [] [] t142544 = true := by
  dsimp only [t142544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176066_ok]
  decide +kernel
def t142543 : CertTree := (.branch false t176062 [(2,t176063),(6,t176064),(8,t176065)])
theorem t142543_ok : checkTreeNode 12 85 12 [1,5,0,4,7,9,0,3,0,8,2] [] [] t142543 = true := by
  dsimp only [t142543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176062_ok,t176063_ok,t176064_ok,t176065_ok]
  decide +kernel
def t103501 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t103501_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,8,3,10,7,2] [] [] t103501 = true := by
  decide +kernel
def t103500 : CertTree := (.advance 6 8 t142596)
theorem t103500_ok : checkTreeNode 12 85 11 [1,5,0,4,0,10,8,3,0,7,2] [] [] t103500 = true := by
  dsimp only [t103500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142596_ok]
  decide +kernel
def t103499 : CertTree := (.advance 6 8 t142595)
theorem t103499_ok : checkTreeNode 12 85 11 [1,5,0,4,10,0,8,3,0,7,2] [] [] t103499 = true := by
  dsimp only [t103499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142595_ok]
  decide +kernel
def t103498 : CertTree := (.advance 6 8 t142594)
theorem t103498_ok : checkTreeNode 12 85 11 [1,5,10,4,0,0,8,3,0,7,2] [] [] t103498 = true := by
  dsimp only [t103498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142594_ok]
  decide +kernel
def t103497 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103497_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,8,3,0,7,2] [10] [] t103497 = true := by
  decide +kernel
def t103496 : CertTree := (.branch false t142590 [(2,t142591),(4,t142592),(6,t142593)])
theorem t103496_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,0,3,10,7,2] [] [] t103496 = true := by
  dsimp only [t103496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142590_ok,t142591_ok,t142592_ok,t142593_ok]
  decide +kernel
def t103495 : CertTree := (.branch false t142586 [(2,t142587),(4,t142588),(8,t142589)])
theorem t103495_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,10,3,0,7,2] [] [] t103495 = true := by
  dsimp only [t103495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142586_ok,t142587_ok,t142588_ok,t142589_ok]
  decide +kernel
def t103494 : CertTree := (.branch false t142582 [(2,t142583),(6,t142584),(8,t142585)])
theorem t103494_ok : checkTreeNode 12 85 11 [1,5,0,4,10,8,0,3,0,7,2] [] [] t103494 = true := by
  dsimp only [t103494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142582_ok,t142583_ok,t142584_ok,t142585_ok]
  decide +kernel
def t103493 : CertTree := (.branch false t142578 [(4,t142579),(6,t142580),(8,t142581)])
theorem t103493_ok : checkTreeNode 12 85 11 [1,5,10,4,0,8,0,3,0,7,2] [] [] t103493 = true := by
  dsimp only [t103493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142578_ok,t142579_ok,t142580_ok,t142581_ok]
  decide +kernel
def t103492 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103492_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,0,3,0,7,2] [10] [] t103492 = true := by
  decide +kernel
def t103491 : CertTree := (.branch false t142574 [(2,t142575),(5,t142576),(6,t142577)])
theorem t103491_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,0,3,10,7,2] [] [] t103491 = true := by
  dsimp only [t103491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142574_ok,t142575_ok,t142576_ok,t142577_ok]
  decide +kernel
def t103490 : CertTree := (.branch false t142570 [(2,t142571),(5,t142572),(8,t142573)])
theorem t103490_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,10,3,0,7,2] [] [] t103490 = true := by
  dsimp only [t103490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142570_ok,t142571_ok,t142572_ok,t142573_ok]
  decide +kernel
def t103489 : CertTree := (.branch false t142566 [(2,t142567),(6,t142568),(8,t142569)])
theorem t103489_ok : checkTreeNode 12 85 11 [1,5,0,4,8,10,0,3,0,7,2] [] [] t103489 = true := by
  dsimp only [t103489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142566_ok,t142567_ok,t142568_ok,t142569_ok]
  decide +kernel
def t103488 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t103488_ok : checkTreeNode 12 85 11 [1,5,10,4,8,0,0,3,0,7,2] [] [] t103488 = true := by
  decide +kernel
def t103487 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103487_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,0,3,0,7,2] [10] [] t103487 = true := by
  decide +kernel
def t103486 : CertTree := (.branch false t142562 [(2,t142563),(6,t142564),(9,t142565)])
theorem t103486_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,0,3,7,0,2] [] [] t103486 = true := by
  dsimp only [t103486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142562_ok,t142563_ok,t142564_ok,t142565_ok]
  decide +kernel
def t103485 : CertTree := (.branch false t142558 [(2,t142559),(6,t142560),(9,t142561)])
theorem t103485_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,0,3,7,0,2] [] [] t103485 = true := by
  dsimp only [t103485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142558_ok,t142559_ok,t142560_ok,t142561_ok]
  decide +kernel
def t103484 : CertTree := (.advance 9 11 t142557)
theorem t103484_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,7,3,0,9,2] [] [] t103484 = true := by
  dsimp only [t103484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142557_ok]
  decide +kernel
def t103483 : CertTree := (.branch false t142553 [(2,t142554),(4,t142555),(6,t142556)])
theorem t103483_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,0,3,9,8,2] [] [] t103483 = true := by
  dsimp only [t103483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142553_ok,t142554_ok,t142555_ok,t142556_ok]
  decide +kernel
def t103482 : CertTree := (.branch false t142549 [(2,t142550),(4,t142551),(8,t142552)])
theorem t103482_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,9,3,0,8,2] [] [] t103482 = true := by
  dsimp only [t103482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142549_ok,t142550_ok,t142551_ok,t142552_ok]
  decide +kernel
def t103481 : CertTree := (.branch false t142545 [(2,t142546),(6,t142547),(8,t142548)])
theorem t103481_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,3,0,8,2] [] [] t103481 = true := by
  dsimp only [t103481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142545_ok,t142546_ok,t142547_ok,t142548_ok]
  decide +kernel
def t103480 : CertTree := (.conflictDup 3 6 8 11)
theorem t103480_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,3,8,10,2] [] [] t103480 = true := by
  decide +kernel
def t103479 : CertTree := (.conflictDup 3 5 6 8)
theorem t103479_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,10,3,8,0,2] [] [] t103479 = true := by
  decide +kernel
def t103478 : CertTree := (.conflictDup 0 3 4 6)
theorem t103478_ok : checkTreeNode 12 85 11 [1,5,10,4,9,7,0,3,8,0,2] [] [] t103478 = true := by
  decide +kernel
def t103477 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103477_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,3,8,0,2] [10] [] t103477 = true := by
  decide +kernel
def t103476 : CertTree := (.conflictDup 3 6 8 10)
theorem t103476_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,0,3,10,9,2] [] [] t103476 = true := by
  decide +kernel
def t103475 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e34518828c2),(3,p 0x4a52)] [])
theorem t103475_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,10,3,0,9,2] [] [] t103475 = true := by
  decide +kernel
def t103474 : CertTree := (.conflictDup 1 3 4 6)
theorem t103474_ok : checkTreeNode 12 85 11 [1,5,10,4,8,7,0,3,0,9,2] [] [] t103474 = true := by
  decide +kernel
def t103473 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103473_ok : checkTreeNode 12 85 11 [1,5,0,4,8,7,0,3,0,9,2] [10] [] t103473 = true := by
  decide +kernel
def t103472 : CertTree := (.advance 3 5 t142544)
theorem t103472_ok : checkTreeNode 12 85 11 [1,5,0,4,7,0,0,3,9,8,2] [] [] t103472 = true := by
  dsimp only [t103472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142544_ok]
  decide +kernel
def t103471 : CertTree := (.advance 3 5 t142543)
theorem t103471_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,0,3,0,8,2] [] [] t103471 = true := by
  dsimp only [t103471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142543_ok]
  decide +kernel
def t103470 : CertTree := (.conflictDup 7 9 9 11)
theorem t103470_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,0,3,9,10,2] [] [] t103470 = true := by
  decide +kernel
def t103469 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t103469_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,10,3,9,0,2] [] [] t103469 = true := by
  decide +kernel
def t103468 : CertTree := (.conflictDup 1 3 4 6)
theorem t103468_ok : checkTreeNode 12 85 11 [1,5,10,4,7,8,0,3,9,0,2] [] [] t103468 = true := by
  decide +kernel
def t103467 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103467_ok : checkTreeNode 12 85 11 [1,5,0,4,7,8,0,3,9,0,2] [10] [] t103467 = true := by
  decide +kernel
def t65507 : CertTree := (.branch false t103497 [(2,t103498),(4,t103499),(5,t103500),(8,t103501)])
theorem t65507_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,8,3,0,7,2] [] [] t65507 = true := by
  dsimp only [t65507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103497_ok,t103498_ok,t103499_ok,t103500_ok,t103501_ok]
  decide +kernel
def t65506 : CertTree := (.branch false t103492 [(2,t103493),(4,t103494),(6,t103495),(8,t103496)])
theorem t65506_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,3,0,7,2] [] [] t65506 = true := by
  dsimp only [t65506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103492_ok,t103493_ok,t103494_ok,t103495_ok,t103496_ok]
  decide +kernel
def t65505 : CertTree := (.branch false t103487 [(2,t103488),(5,t103489),(6,t103490),(8,t103491)])
theorem t65505_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,0,3,0,7,2] [] [] t65505 = true := by
  dsimp only [t65505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103487_ok,t103488_ok,t103489_ok,t103490_ok,t103491_ok]
  decide +kernel
def t65504 : CertTree := (.dual 20 [(3,p 0x1320e61a314824418820c2),(1,p 0x2641cc34629020c6),(4,p 0x294a)] [])
theorem t65504_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,3,7,9,2] [] [] t65504 = true := by
  decide +kernel
def t65503 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65503_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,9,3,7,0,2] [] [] t65503 = true := by
  decide +kernel
def t65502 : CertTree := (.advance 7 9 t103486)
theorem t65502_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,0,3,7,0,2] [] [] t65502 = true := by
  dsimp only [t65502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103486_ok]
  decide +kernel
def t65501 : CertTree := (.dual 9998 [(222,p 0xb96a48b520b9273111ca40c51852882942),(111,p 0x2e5a922d482641cc3c72902946),(889,p 0x2e5a922d482641cc3c62902946),(111,p 0x2e5a9229482639cc3c62902946),(389,p 0xb96a48f1ce6162948),(111,p 0xa52839ce)] [])
theorem t65501_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,0,3,7,0,2] [] [] t65501 = true := by
  decide +kernel
def t65500 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65500_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,3,7,0,2] [9] [] t65500 = true := by
  decide +kernel
def t65499 : CertTree := (.dual 10003 [(1429,p 0x1344631431882c418820c2),(2857,p 0x1e318c)] [])
theorem t65499_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,0,3,7,9,2] [] [] t65499 = true := by
  decide +kernel
def t65498 : CertTree := (.conflictDup 3 5 6 8)
theorem t65498_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,9,3,7,0,2] [] [] t65498 = true := by
  decide +kernel
def t65497 : CertTree := (.advance 7 9 t103485)
theorem t65497_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,0,3,7,0,2] [] [] t65497 = true := by
  dsimp only [t65497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103485_ok]
  decide +kernel
def t65496 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t65496_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,0,3,7,0,2] [] [] t65496 = true := by
  decide +kernel
def t65495 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t65495_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,0,3,7,0,2] [9] [] t65495 = true := by
  decide +kernel
def t65494 : CertTree := (.advance 6 8 t103484)
theorem t65494_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,3,0,9,2] [] [] t65494 = true := by
  dsimp only [t65494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103484_ok]
  decide +kernel
def t65493 : CertTree := (.dual 10002 [(680,p 0x5cb5245a902d4722394834518828c2),(194,p 0x5cb5245a902d472239482c418820c2),(97,p 0x5cb5245a902d471a29482c418820c2),(194,p 0x5cb5245a902d471a294824418820c2)] [])
theorem t65493_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,3,9,0,2] [] [] t65493 = true := by
  decide +kernel
def t65492 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c4a4c2c518828c2),(238,p 0x2eb96940b49c4a4c2c418820c2),(238,p 0xba64a5024318818c2),(953,p 0xb52818c6)] [])
theorem t65492_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,7,3,0,0,2] [] [] t65492 = true := by
  decide +kernel
def t65491 : CertTree := (.conflictDup 1 4 5 8)
theorem t65491_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,7,3,0,0,2] [] [] t65491 = true := by
  decide +kernel
def t65490 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65490_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,7,3,0,0,2] [9] [] t65490 = true := by
  decide +kernel
def t65489 : CertTree := (.advance 9 11 t103483)
theorem t65489_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,3,9,8,2] [] [] t65489 = true := by
  dsimp only [t65489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103483_ok]
  decide +kernel
def t65488 : CertTree := (.advance 9 11 t103482)
theorem t65488_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,9,3,0,8,2] [] [] t65488 = true := by
  dsimp only [t65488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103482_ok]
  decide +kernel
def t65487 : CertTree := (.advance 9 11 t103481)
theorem t65487_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,0,3,0,8,2] [] [] t65487 = true := by
  dsimp only [t65487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103481_ok]
  decide +kernel
def t65486 : CertTree := (.dual 10001 [(476,p 0x172d282641cc3462902946),(953,p 0x1729282241cc3462902946),(952,p 0x992941120e61a2948)] [])
theorem t65486_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,0,3,0,8,2] [] [] t65486 = true := by
  decide +kernel
def t65485 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65485_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,3,0,8,2] [9] [] t65485 = true := by
  decide +kernel
def t65484 : CertTree := (.conflictDup 7 9 9 11)
theorem t65484_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,3,8,9,2] [] [] t65484 = true := by
  decide +kernel
def t65483 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65483_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,9,3,8,0,2] [] [] t65483 = true := by
  decide +kernel
def t65482 : CertTree := (.branch false t103477 [(2,t103478),(6,t103479),(9,t103480)])
theorem t65482_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,0,3,8,0,2] [] [] t65482 = true := by
  dsimp only [t65482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103477_ok,t103478_ok,t103479_ok,t103480_ok]
  decide +kernel
def t65481 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65481_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,0,3,8,0,2] [] [] t65481 = true := by
  decide +kernel
def t65480 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65480_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,3,8,0,2] [9] [] t65480 = true := by
  decide +kernel
def t65479 : CertTree := (.conflictDup 6 8 9 11)
theorem t65479_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,3,0,9,2] [] [] t65479 = true := by
  decide +kernel
def t65478 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65478_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,3,9,0,2] [] [] t65478 = true := by
  decide +kernel
def t65477 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c4a4c2c518828c2),(238,p 0x2eb96940b49c4a4c2c418820c2),(238,p 0xba64a5024318818c2),(953,p 0xb52818c6)] [])
theorem t65477_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,8,3,0,0,2] [] [] t65477 = true := by
  decide +kernel
def t65476 : CertTree := (.conflictDup 1 4 5 8)
theorem t65476_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,8,3,0,0,2] [] [] t65476 = true := by
  decide +kernel
def t65475 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65475_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,3,0,0,2] [9] [] t65475 = true := by
  decide +kernel
def t65474 : CertTree := (.branch false t103473 [(2,t103474),(6,t103475),(8,t103476)])
theorem t65474_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,3,0,9,2] [] [] t65474 = true := by
  dsimp only [t65474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103473_ok,t103474_ok,t103475_ok,t103476_ok]
  decide +kernel
def t65473 : CertTree := (.conflictDup 3 5 7 9)
theorem t65473_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,3,9,0,2] [] [] t65473 = true := by
  decide +kernel
def t65472 : CertTree := (.conflictDup 3 5 6 8)
theorem t65472_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,9,3,0,0,2] [] [] t65472 = true := by
  decide +kernel
def t65471 : CertTree := (.conflictDup 0 3 4 6)
theorem t65471_ok : checkTreeNode 12 85 10 [1,5,9,4,8,7,0,3,0,0,2] [] [] t65471 = true := by
  decide +kernel
def t65470 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65470_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,3,0,0,2] [9] [] t65470 = true := by
  decide +kernel
def t65469 : CertTree := (.advance 9 11 t103472)
theorem t65469_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,0,3,9,8,2] [] [] t65469 = true := by
  dsimp only [t65469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103472_ok]
  decide +kernel
def t65468 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t65468_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,9,3,0,8,2] [] [] t65468 = true := by
  decide +kernel
def t65467 : CertTree := (.advance 9 11 t103471)
theorem t65467_ok : checkTreeNode 12 85 10 [1,5,0,4,7,9,0,3,0,8,2] [] [] t65467 = true := by
  dsimp only [t65467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103471_ok]
  decide +kernel
def t65466 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t65466_ok : checkTreeNode 12 85 10 [1,5,9,4,7,0,0,3,0,8,2] [] [] t65466 = true := by
  decide +kernel
def t65465 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t65465_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,0,3,0,8,2] [9] [] t65465 = true := by
  decide +kernel
def t65464 : CertTree := (.conflictDup 3 5 9 11)
theorem t65464_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,3,0,9,2] [] [] t65464 = true := by
  decide +kernel
def t65463 : CertTree := (.branch false t103467 [(2,t103468),(6,t103469),(9,t103470)])
theorem t65463_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,3,9,0,2] [] [] t65463 = true := by
  dsimp only [t65463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103467_ok,t103468_ok,t103469_ok,t103470_ok]
  decide +kernel
def t65462 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c4a4c2c518828c2),(238,p 0x2eb96940b49c4a4c2c418820c2),(238,p 0xba64a5024318818c2),(953,p 0xb52818c6)] [])
theorem t65462_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,9,3,0,0,2] [] [] t65462 = true := by
  decide +kernel
def t65461 : CertTree := (.conflictDup 0 3 4 6)
theorem t65461_ok : checkTreeNode 12 85 10 [1,5,9,4,7,8,0,3,0,0,2] [] [] t65461 = true := by
  decide +kernel
def t65460 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65460_ok : checkTreeNode 12 85 10 [1,5,0,4,7,8,0,3,0,0,2] [9] [] t65460 = true := by
  decide +kernel
def t35148 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t35148_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,3,8,7,2] [] [] t35148 = true := by
  decide +kernel
def t35147 : CertTree := (.advance 9 11 t65507)
theorem t35147_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,8,3,0,7,2] [] [] t35147 = true := by
  dsimp only [t35147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65507_ok]
  decide +kernel
def t35146 : CertTree := (.advance 9 11 t65506)
theorem t35146_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,0,3,0,7,2] [] [] t35146 = true := by
  dsimp only [t35146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65506_ok]
  decide +kernel
def t35145 : CertTree := (.advance 9 11 t65505)
theorem t35145_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,0,3,0,7,2] [] [] t35145 = true := by
  dsimp only [t35145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65505_ok]
  decide +kernel
def t35144 : CertTree := (.dual 9 [(1,p 0xb96941344d18a40a51852882942),(1,p 0x132528228962948)] [])
theorem t35144_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,0,3,0,7,2] [] [] t35144 = true := by
  decide +kernel
def t35143 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t35143_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,3,0,7,2] [8] [] t35143 = true := by
  decide +kernel
def t35142 : CertTree := (.conflictDup 7 9 9 11)
theorem t35142_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,3,7,8,2] [] [] t35142 = true := by
  decide +kernel
def t35141 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35141_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,8,3,7,0,2] [] [] t35141 = true := by
  decide +kernel
def t35140 : CertTree := (.branch false t65500 [(2,t65501),(4,t65502),(6,t65503),(9,t65504)])
theorem t35140_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,0,3,7,0,2] [] [] t35140 = true := by
  dsimp only [t35140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65500_ok,t65501_ok,t65502_ok,t65503_ok,t65504_ok]
  decide +kernel
def t35139 : CertTree := (.branch false t65495 [(2,t65496),(5,t65497),(6,t65498),(9,t65499)])
theorem t35139_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,0,3,7,0,2] [] [] t35139 = true := by
  dsimp only [t35139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65495_ok,t65496_ok,t65497_ok,t65498_ok,t65499_ok]
  decide +kernel
def t35138 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t35138_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,0,3,7,0,2] [] [] t35138 = true := by
  decide +kernel
def t35137 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t35137_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,3,7,0,2] [8] [] t35137 = true := by
  decide +kernel
def t35136 : CertTree := (.conflictDup 6 8 9 11)
theorem t35136_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,3,0,8,2] [] [] t35136 = true := by
  decide +kernel
def t35135 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35135_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,3,8,0,2] [] [] t35135 = true := by
  decide +kernel
def t35134 : CertTree := (.branch false t65490 [(2,t65491),(4,t65492),(8,t65493),(9,t65494)])
theorem t35134_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,7,3,0,0,2] [] [] t35134 = true := by
  dsimp only [t35134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65490_ok,t65491_ok,t65492_ok,t65493_ok,t65494_ok]
  decide +kernel
def t35133 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t35133_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,7,3,0,0,2] [] [] t35133 = true := by
  decide +kernel
def t35132 : CertTree := (.dual 2 [(1,p 0x174c94a07962948)] [])
theorem t35132_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,7,3,0,0,2] [] [] t35132 = true := by
  decide +kernel
def t35131 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t35131_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,3,0,0,2] [8] [] t35131 = true := by
  decide +kernel
def t35130 : CertTree := (.branch false t65485 [(2,t65486),(4,t65487),(6,t65488),(8,t65489)])
theorem t35130_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,3,0,8,2] [] [] t35130 = true := by
  dsimp only [t35130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65485_ok,t65486_ok,t65487_ok,t65488_ok,t65489_ok]
  decide +kernel
def t35129 : CertTree := (.branch false t65480 [(2,t65481),(4,t65482),(6,t65483),(9,t65484)])
theorem t35129_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,3,8,0,2] [] [] t35129 = true := by
  dsimp only [t35129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65480_ok,t65481_ok,t65482_ok,t65483_ok,t65484_ok]
  decide +kernel
def t35128 : CertTree := (.branch false t65475 [(2,t65476),(4,t65477),(8,t65478),(9,t65479)])
theorem t35128_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,8,3,0,0,2] [] [] t35128 = true := by
  dsimp only [t35128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65475_ok,t65476_ok,t65477_ok,t65478_ok,t65479_ok]
  decide +kernel
def t35127 : CertTree := (.branch false t65470 [(2,t65471),(6,t65472),(8,t65473),(9,t65474)])
theorem t35127_ok : checkTreeNode 12 85 9 [1,5,0,4,8,7,0,3,0,0,2] [] [] t35127 = true := by
  dsimp only [t35127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65470_ok,t65471_ok,t65472_ok,t65473_ok,t65474_ok]
  decide +kernel
def t35126 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t35126_ok : checkTreeNode 12 85 9 [1,5,8,4,0,7,0,3,0,0,2] [] [] t35126 = true := by
  decide +kernel
def t35125 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t35125_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,3,0,0,2] [8] [] t35125 = true := by
  decide +kernel
def t35124 : CertTree := (.branch false t65465 [(2,t65466),(5,t65467),(6,t65468),(8,t65469)])
theorem t35124_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,3,0,8,2] [] [] t35124 = true := by
  dsimp only [t35124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65465_ok,t65466_ok,t65467_ok,t65468_ok,t65469_ok]
  decide +kernel
def t35123 : CertTree := (.conflictDup 3 5 7 9)
theorem t35123_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,3,8,0,2] [] [] t35123 = true := by
  decide +kernel
def t35122 : CertTree := (.conflictDup 3 5 6 8)
theorem t35122_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,8,3,0,0,2] [] [] t35122 = true := by
  decide +kernel
def t35121 : CertTree := (.branch false t65460 [(2,t65461),(6,t65462),(8,t65463),(9,t65464)])
theorem t35121_ok : checkTreeNode 12 85 9 [1,5,0,4,7,8,0,3,0,0,2] [] [] t35121 = true := by
  dsimp only [t35121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65460_ok,t65461_ok,t65462_ok,t65463_ok,t65464_ok]
  decide +kernel
def t35120 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t35120_ok : checkTreeNode 12 85 9 [1,5,8,4,7,0,0,3,0,0,2] [] [] t35120 = true := by
  decide +kernel
def t35119 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t35119_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,3,0,0,2] [8] [] t35119 = true := by
  decide +kernel
def t17778 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t17778_ok : checkTreeNode 12 85 8 [1,0,5,4,0,0,0,3,7,6,2] [] [] t17778 = true := by
  decide +kernel
def t17777 : CertTree := (.dual 10001 [(781,p 0xb96940b49c9a2394818a3162882),(313,p 0xb96940949c89a294814a3122082),(156,p 0xd14a50a1082),(781,p 0x18c60a1082)] [])
theorem t17777_ok : checkTreeNode 12 85 8 [1,0,5,4,0,0,7,3,0,6,2] [] [] t17777 = true := by
  decide +kernel
def t17776 : CertTree := (.dual 10002 [(833,p 0xb96941320e61e314818a3122082),(834,p 0xb94941120e61a314814a3122082),(1666,p 0x39ce)] [])
theorem t17776_ok : checkTreeNode 12 85 8 [1,0,5,4,0,7,0,3,0,6,2] [] [] t17776 = true := by
  decide +kernel
def t17775 : CertTree := (.dual 10004 [(313,p 0xb969413447314398818c3162882),(312,p 0xb969413447314318818c3122082),(938,p 0x5cb4a08a2318a18c4122082),(624,p 0x1e318c),(1563,p 0x39ce)] [])
theorem t17775_ok : checkTreeNode 12 85 8 [1,0,5,4,7,0,0,3,0,6,2] [] [] t17775 = true := by
  decide +kernel
def t17774 : CertTree := (.conflictDup 0 2 9 11)
theorem t17774_ok : checkTreeNode 12 85 8 [1,7,5,4,0,0,0,3,0,6,2] [] [] t17774 = true := by
  decide +kernel
def t17773 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t17773_ok : checkTreeNode 12 85 8 [1,0,5,4,0,0,0,3,0,6,2] [7] [] t17773 = true := by
  decide +kernel
def t17772 : CertTree := (.branch false t35143 [(2,t35144),(4,t35145),(5,t35146),(6,t35147),(8,t35148)])
theorem t17772_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,3,0,7,2] [] [] t17772 = true := by
  dsimp only [t17772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35143_ok,t35144_ok,t35145_ok,t35146_ok,t35147_ok,t35148_ok]
  decide +kernel
def t17771 : CertTree := (.branch false t35137 [(2,t35138),(4,t35139),(5,t35140),(6,t35141),(9,t35142)])
theorem t17771_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,3,7,0,2] [] [] t17771 = true := by
  dsimp only [t17771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35137_ok,t35138_ok,t35139_ok,t35140_ok,t35141_ok,t35142_ok]
  decide +kernel
def t17770 : CertTree := (.branch false t35131 [(2,t35132),(4,t35133),(5,t35134),(8,t35135),(9,t35136)])
theorem t17770_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,7,3,0,0,2] [] [] t17770 = true := by
  dsimp only [t17770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35131_ok,t35132_ok,t35133_ok,t35134_ok,t35135_ok,t35136_ok]
  decide +kernel
def t17769 : CertTree := (.branch false t35125 [(2,t35126),(4,t35127),(6,t35128),(8,t35129),(9,t35130)])
theorem t17769_ok : checkTreeNode 12 85 8 [1,5,0,4,0,7,0,3,0,0,2] [] [] t17769 = true := by
  dsimp only [t17769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35125_ok,t35126_ok,t35127_ok,t35128_ok,t35129_ok,t35130_ok]
  decide +kernel
def t17768 : CertTree := (.branch false t35119 [(2,t35120),(5,t35121),(6,t35122),(8,t35123),(9,t35124)])
theorem t17768_ok : checkTreeNode 12 85 8 [1,5,0,4,7,0,0,3,0,0,2] [] [] t17768 = true := by
  dsimp only [t17768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35119_ok,t35120_ok,t35121_ok,t35122_ok,t35123_ok,t35124_ok]
  decide +kernel
def t17767 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t17767_ok : checkTreeNode 12 85 8 [1,5,7,4,0,0,0,3,0,0,2] [] [] t17767 = true := by
  decide +kernel
def t17766 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t17766_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,3,0,0,2] [7] [] t17766 = true := by
  decide +kernel
def t8288 : CertTree := (.branch false t17773 [(1,t17774),(4,t17775),(5,t17776),(6,t17777),(8,t17778)])
theorem t8288_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,0,3,0,6,2] [] [] t8288 = true := by
  dsimp only [t8288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17773_ok,t17774_ok,t17775_ok,t17776_ok,t17777_ok,t17778_ok]
  decide +kernel
def t8287 : CertTree := (.conflictDup 2 4 7 9)
theorem t8287_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,0,3,6,0,2] [] [] t8287 = true := by
  decide +kernel
def t8286 : CertTree := (.conflictDup 2 4 6 8)
theorem t8286_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,6,3,0,0,2] [] [] t8286 = true := by
  decide +kernel
def t8285 : CertTree := (.dual 10002 [(306,p 0x2eb9694172ce622414820a31a3082),(612,p 0x2eb96941320e61a314814a3122082),(409,p 0x2eb94941120e61a314814a3122082),(408,p 0x5a941ce70a1082)] [])
theorem t8285_ok : checkTreeNode 12 85 7 [1,0,5,4,0,6,0,3,0,0,2] [] [] t8285 = true := by
  decide +kernel
def t8284 : CertTree := (.dual 10001 [(625,p 0x2eb9694174c8314398818c3162882),(208,p 0x175cb4a08a2398a18c4162882),(209,p 0x175cb4a08a2398a18c4122082),(208,p 0x175cb4a089e318a18c4122082),(417,p 0x16a50f18c60a1082)] [])
theorem t8284_ok : checkTreeNode 12 85 7 [1,0,5,4,6,0,0,3,0,0,2] [] [] t8284 = true := by
  decide +kernel
def t8283 : CertTree := (.dual 10002 [(55,p 0x2eb9694174d11ca40c51862883142),(164,p 0x2eb9694174d11ca40c51852882942),(54,p 0x2eb96941345118a40c51852882942),(765,p 0xbae5a504d13c62902946),(55,p 0xbae52504513c62902946),(492,p 0x172d292279a2948),(328,p 0x5c94a479e294a),(218,p 0xb52879a294a)] [])
theorem t8283_ok : checkTreeNode 12 85 7 [1,6,5,4,0,0,0,3,0,0,2] [] [] t8283 = true := by
  decide +kernel
def t8282 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394818a3162882),(1,p 0x5d72d282689e314814a3122082),(2,p 0x2eb96941144f18a4122082),(3,p 0xb9694913cd14a40e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t8282_ok : checkTreeNode 12 85 7 [1,0,5,4,0,0,0,3,0,0,2] [6] [] t8282 = true := by
  decide +kernel
def t8281 : CertTree := (.branch false t17766 [(2,t17767),(4,t17768),(5,t17769),(6,t17770),(8,t17771),(9,t17772)])
theorem t8281_ok : checkTreeNode 12 85 7 [1,5,0,4,0,0,0,3,0,0,2] [] [] t8281 = true := by
  dsimp only [t8281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17766_ok,t17767_ok,t17768_ok,t17769_ok,t17770_ok,t17771_ok,t17772_ok]
  decide +kernel
def t3135 : CertTree := (.branch false t8282 [(1,t8283),(4,t8284),(5,t8285),(6,t8286),(8,t8287),(9,t8288)])
theorem t3135_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,0,3,0,0,2] [] [] t3135 = true := by
  dsimp only [t3135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8282_ok,t8283_ok,t8284_ok,t8285_ok,t8286_ok,t8287_ok,t8288_ok]
  decide +kernel
def t3134 : CertTree := (.advance 0 2 t8281)
theorem t3134_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,0,3,0,0,2] [] [] t3134 = true := by
  dsimp only [t3134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8281_ok]
  decide +kernel
end Pure12L85
