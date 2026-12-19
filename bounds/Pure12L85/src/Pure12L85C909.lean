import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208343 : CertTree := (.conflictDup 0 4 7 9)
theorem t208343_ok : checkTreeNode 12 85 16 [1,5,15,2,11,8,10,14,9,3,4] [] [] t208343 = true := by
  decide +kernel
def t208342 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208342_ok : checkTreeNode 12 85 16 [1,5,0,2,11,8,10,14,9,3,4] [15] [] t208342 = true := by
  decide +kernel
def t207863 : CertTree := (.conflictDup 5 7 8 10)
theorem t207863_ok : checkTreeNode 12 85 15 [2,4,0,12,1,10,9,7,14,5,3] [] [] t207863 = true := by
  decide +kernel
def t207862 : CertTree := (.conflictDup 2 4 5 8)
theorem t207862_ok : checkTreeNode 12 85 15 [2,4,14,12,1,10,9,7,0,5,3] [] [] t207862 = true := by
  decide +kernel
def t207861 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207861_ok : checkTreeNode 12 85 15 [2,4,0,12,1,10,9,7,0,5,3] [14] [] t207861 = true := by
  decide +kernel
def t207860 : CertTree := (.conflictDup 4 7 8 11)
theorem t207860_ok : checkTreeNode 12 85 15 [2,4,0,10,1,12,9,7,14,5,3] [] [] t207860 = true := by
  decide +kernel
def t207859 : CertTree := (.conflictDup 1 4 5 8)
theorem t207859_ok : checkTreeNode 12 85 15 [2,4,14,10,1,12,9,7,0,5,3] [] [] t207859 = true := by
  decide +kernel
def t207858 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207858_ok : checkTreeNode 12 85 15 [2,4,0,10,1,12,9,7,0,5,3] [14] [] t207858 = true := by
  decide +kernel
def t207857 : CertTree := (.conflictDup 5 7 7 10)
theorem t207857_ok : checkTreeNode 12 85 15 [2,4,0,12,1,9,14,7,11,5,3] [] [] t207857 = true := by
  decide +kernel
def t207856 : CertTree := (.conflictDup 2 4 7 11)
theorem t207856_ok : checkTreeNode 12 85 15 [2,4,14,12,1,9,0,7,11,5,3] [] [] t207856 = true := by
  decide +kernel
def t207855 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207855_ok : checkTreeNode 12 85 15 [2,4,0,12,1,9,0,7,11,5,3] [14] [] t207855 = true := by
  decide +kernel
def t207854 : CertTree := (.conflictDup 3 6 8 11)
theorem t207854_ok : checkTreeNode 12 85 15 [2,4,0,12,1,9,11,7,14,5,3] [] [] t207854 = true := by
  decide +kernel
def t207853 : CertTree := (.conflictDup 1 3 6 8)
theorem t207853_ok : checkTreeNode 12 85 15 [2,4,14,12,1,9,11,7,0,5,3] [] [] t207853 = true := by
  decide +kernel
def t207852 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207852_ok : checkTreeNode 12 85 15 [2,4,0,12,1,9,11,7,0,5,3] [14] [] t207852 = true := by
  decide +kernel
def t207851 : CertTree := (.conflictDup 5 7 8 11)
theorem t207851_ok : checkTreeNode 12 85 15 [2,4,0,11,1,9,13,7,14,5,3] [] [] t207851 = true := by
  decide +kernel
def t207850 : CertTree := (.conflictDup 0 3 6 8)
theorem t207850_ok : checkTreeNode 12 85 15 [2,4,14,11,1,9,13,7,0,5,3] [] [] t207850 = true := by
  decide +kernel
def t207849 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207849_ok : checkTreeNode 12 85 15 [2,4,0,11,1,9,13,7,0,5,3] [14] [] t207849 = true := by
  decide +kernel
def t207848 : CertTree := (.conflictDup 5 7 7 11)
theorem t207848_ok : checkTreeNode 12 85 15 [2,4,0,9,1,12,14,7,11,5,3] [] [] t207848 = true := by
  decide +kernel
def t207847 : CertTree := (.conflictDup 2 4 7 10)
theorem t207847_ok : checkTreeNode 12 85 15 [2,4,14,9,1,12,0,7,11,5,3] [] [] t207847 = true := by
  decide +kernel
def t207846 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207846_ok : checkTreeNode 12 85 15 [2,4,0,9,1,12,0,7,11,5,3] [14] [] t207846 = true := by
  decide +kernel
def t207845 : CertTree := (.conflictDup 3 6 8 11)
theorem t207845_ok : checkTreeNode 12 85 15 [2,4,0,9,1,12,11,7,14,5,3] [] [] t207845 = true := by
  decide +kernel
def t207844 : CertTree := (.conflictDup 1 3 6 8)
theorem t207844_ok : checkTreeNode 12 85 15 [2,4,14,9,1,12,11,7,0,5,3] [] [] t207844 = true := by
  decide +kernel
def t207843 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207843_ok : checkTreeNode 12 85 15 [2,4,0,9,1,12,11,7,0,5,3] [14] [] t207843 = true := by
  decide +kernel
def t207842 : CertTree := (.conflictDup 4 7 8 11)
theorem t207842_ok : checkTreeNode 12 85 15 [2,4,9,0,1,11,10,7,14,5,3] [] [] t207842 = true := by
  decide +kernel
def t207841 : CertTree := (.conflictDup 1 5 5 8)
theorem t207841_ok : checkTreeNode 12 85 15 [2,4,9,14,1,11,10,7,0,5,3] [] [] t207841 = true := by
  decide +kernel
def t207840 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207840_ok : checkTreeNode 12 85 15 [2,4,9,0,1,11,10,7,0,5,3] [14] [] t207840 = true := by
  decide +kernel
def t207839 : CertTree := (.conflictDup 5 7 7 10)
theorem t207839_ok : checkTreeNode 12 85 15 [2,4,9,0,1,10,14,7,12,5,3] [] [] t207839 = true := by
  decide +kernel
def t207838 : CertTree := (.conflictDup 1 4 7 11)
theorem t207838_ok : checkTreeNode 12 85 15 [2,4,9,14,1,10,0,7,12,5,3] [] [] t207838 = true := by
  decide +kernel
def t207837 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207837_ok : checkTreeNode 12 85 15 [2,4,9,0,1,10,0,7,12,5,3] [14] [] t207837 = true := by
  decide +kernel
def t207836 : CertTree := (.conflictDup 5 7 8 11)
theorem t207836_ok : checkTreeNode 12 85 15 [2,4,9,0,1,10,12,7,14,5,3] [] [] t207836 = true := by
  decide +kernel
def t207835 : CertTree := (.conflictDup 0 4 5 8)
theorem t207835_ok : checkTreeNode 12 85 15 [2,4,9,14,1,10,12,7,0,5,3] [] [] t207835 = true := by
  decide +kernel
def t207834 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207834_ok : checkTreeNode 12 85 15 [2,4,9,0,1,10,12,7,0,5,3] [14] [] t207834 = true := by
  decide +kernel
def t201978 : CertTree := (.branch false t208342 [(2,t208343)])
theorem t201978_ok : checkTreeNode 12 85 15 [1,5,0,2,11,8,10,14,9,3,4] [] [] t201978 = true := by
  dsimp only [t201978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208342_ok,t208343_ok]
  decide +kernel
def t201977 : CertTree := (.conflictDup 2 4 8 11)
theorem t201977_ok : checkTreeNode 12 85 15 [1,5,14,2,11,8,10,0,9,3,4] [] [] t201977 = true := by
  decide +kernel
def t201976 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201976_ok : checkTreeNode 12 85 15 [1,5,0,2,11,8,10,0,9,3,4] [14] [] t201976 = true := by
  decide +kernel
def t201975 : CertTree := (.conflictDup 0 3 8 11)
theorem t201975_ok : checkTreeNode 12 85 15 [1,5,14,2,9,8,10,12,13,3,4] [] [] t201975 = true := by
  decide +kernel
def t201974 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201974_ok : checkTreeNode 12 85 15 [1,5,0,2,9,8,10,12,13,3,4] [14] [] t201974 = true := by
  decide +kernel
def t201215 : CertTree := (.conflictDup 4 6 8 10)
theorem t201215_ok : checkTreeNode 12 85 14 [2,4,0,10,1,13,12,7,9,5,3] [] [] t201215 = true := by
  decide +kernel
def t201214 : CertTree := (.conflictDup 1 3 8 11)
theorem t201214_ok : checkTreeNode 12 85 14 [2,4,13,10,1,0,12,7,9,5,3] [] [] t201214 = true := by
  decide +kernel
def t201213 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201213_ok : checkTreeNode 12 85 14 [2,4,0,10,1,0,12,7,9,5,3] [13] [] t201213 = true := by
  decide +kernel
def t201212 : CertTree := (.conflictDup 3 6 7 11)
theorem t201212_ok : checkTreeNode 12 85 14 [2,4,0,11,1,13,9,7,10,5,3] [] [] t201212 = true := by
  decide +kernel
def t201211 : CertTree := (.conflictDup 2 5 7 11)
theorem t201211_ok : checkTreeNode 12 85 14 [2,4,13,11,1,0,9,7,10,5,3] [] [] t201211 = true := by
  decide +kernel
def t201210 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201210_ok : checkTreeNode 12 85 14 [2,4,0,11,1,0,9,7,10,5,3] [13] [] t201210 = true := by
  decide +kernel
def t201209 : CertTree := (.branch false t207861 [(2,t207862),(8,t207863)])
theorem t201209_ok : checkTreeNode 12 85 14 [2,4,0,12,1,10,9,7,0,5,3] [] [] t201209 = true := by
  dsimp only [t201209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207861_ok,t207862_ok,t207863_ok]
  decide +kernel
def t201208 : CertTree := (.conflictDup 3 6 7 10)
theorem t201208_ok : checkTreeNode 12 85 14 [2,4,0,10,1,13,9,7,12,5,3] [] [] t201208 = true := by
  decide +kernel
def t201207 : CertTree := (.conflictDup 1 3 8 10)
theorem t201207_ok : checkTreeNode 12 85 14 [2,4,13,10,1,0,9,7,12,5,3] [] [] t201207 = true := by
  decide +kernel
def t201206 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201206_ok : checkTreeNode 12 85 14 [2,4,0,10,1,0,9,7,12,5,3] [13] [] t201206 = true := by
  decide +kernel
def t201205 : CertTree := (.branch false t207858 [(2,t207859),(8,t207860)])
theorem t201205_ok : checkTreeNode 12 85 14 [2,4,0,10,1,12,9,7,0,5,3] [] [] t201205 = true := by
  dsimp only [t201205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207858_ok,t207859_ok,t207860_ok]
  decide +kernel
def t201204 : CertTree := (.branch false t207855 [(2,t207856),(6,t207857)])
theorem t201204_ok : checkTreeNode 12 85 14 [2,4,0,12,1,9,0,7,11,5,3] [] [] t201204 = true := by
  dsimp only [t201204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207855_ok,t207856_ok,t207857_ok]
  decide +kernel
def t201203 : CertTree := (.branch false t207852 [(2,t207853),(8,t207854)])
theorem t201203_ok : checkTreeNode 12 85 14 [2,4,0,12,1,9,11,7,0,5,3] [] [] t201203 = true := by
  dsimp only [t201203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207852_ok,t207853_ok,t207854_ok]
  decide +kernel
def t201202 : CertTree := (.conflictDup 3 6 8 11)
theorem t201202_ok : checkTreeNode 12 85 14 [2,4,0,11,1,9,0,7,13,5,3] [] [] t201202 = true := by
  decide +kernel
def t201201 : CertTree := (.branch false t207849 [(2,t207850),(8,t207851)])
theorem t201201_ok : checkTreeNode 12 85 14 [2,4,0,11,1,9,13,7,0,5,3] [] [] t201201 = true := by
  dsimp only [t201201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207849_ok,t207850_ok,t207851_ok]
  decide +kernel
def t201200 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t201200_ok : checkTreeNode 12 85 14 [2,4,13,11,1,9,0,7,0,5,3] [] [] t201200 = true := by
  decide +kernel
def t201199 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201199_ok : checkTreeNode 12 85 14 [2,4,0,11,1,9,0,7,0,5,3] [13] [] t201199 = true := by
  decide +kernel
def t201198 : CertTree := (.conflictDup 5 7 8 11)
theorem t201198_ok : checkTreeNode 12 85 14 [2,4,11,0,1,9,12,7,13,5,3] [] [] t201198 = true := by
  decide +kernel
def t201197 : CertTree := (.conflictDup 1 4 5 8)
theorem t201197_ok : checkTreeNode 12 85 14 [2,4,11,13,1,9,12,7,0,5,3] [] [] t201197 = true := by
  decide +kernel
def t201196 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201196_ok : checkTreeNode 12 85 14 [2,4,11,0,1,9,12,7,0,5,3] [13] [] t201196 = true := by
  decide +kernel
def t201195 : CertTree := (.branch false t207846 [(2,t207847),(6,t207848)])
theorem t201195_ok : checkTreeNode 12 85 14 [2,4,0,9,1,12,0,7,11,5,3] [] [] t201195 = true := by
  dsimp only [t201195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207846_ok,t207847_ok,t207848_ok]
  decide +kernel
def t201194 : CertTree := (.conflictDup 5 7 7 10)
theorem t201194_ok : checkTreeNode 12 85 14 [2,4,0,9,1,13,11,7,12,5,3] [] [] t201194 = true := by
  decide +kernel
def t201193 : CertTree := (.conflictDup 1 3 8 10)
theorem t201193_ok : checkTreeNode 12 85 14 [2,4,13,9,1,0,11,7,12,5,3] [] [] t201193 = true := by
  decide +kernel
def t201192 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201192_ok : checkTreeNode 12 85 14 [2,4,0,9,1,0,11,7,12,5,3] [13] [] t201192 = true := by
  decide +kernel
def t201191 : CertTree := (.branch false t207843 [(2,t207844),(8,t207845)])
theorem t201191_ok : checkTreeNode 12 85 14 [2,4,0,9,1,12,11,7,0,5,3] [] [] t201191 = true := by
  dsimp only [t201191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207843_ok,t207844_ok,t207845_ok]
  decide +kernel
def t201190 : CertTree := (.branch false t207840 [(3,t207841),(8,t207842)])
theorem t201190_ok : checkTreeNode 12 85 14 [2,4,9,0,1,11,10,7,0,5,3] [] [] t201190 = true := by
  dsimp only [t201190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207840_ok,t207841_ok,t207842_ok]
  decide +kernel
def t201189 : CertTree := (.branch false t207837 [(3,t207838),(6,t207839)])
theorem t201189_ok : checkTreeNode 12 85 14 [2,4,9,0,1,10,0,7,12,5,3] [] [] t201189 = true := by
  dsimp only [t201189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207837_ok,t207838_ok,t207839_ok]
  decide +kernel
def t201188 : CertTree := (.branch false t207834 [(3,t207835),(8,t207836)])
theorem t201188_ok : checkTreeNode 12 85 14 [2,4,9,0,1,10,12,7,0,5,3] [] [] t201188 = true := by
  dsimp only [t201188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207834_ok,t207835_ok,t207836_ok]
  decide +kernel
def t187533 : CertTree := (.conflictDup 3 6 7 10)
theorem t187533_ok : checkTreeNode 12 85 14 [1,5,0,2,13,8,10,11,9,3,4] [] [] t187533 = true := by
  decide +kernel
def t187532 : CertTree := (.conflictDup 1 4 7 9)
theorem t187532_ok : checkTreeNode 12 85 14 [1,5,13,2,0,8,10,11,9,3,4] [] [] t187532 = true := by
  decide +kernel
def t187531 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187531_ok : checkTreeNode 12 85 14 [1,5,0,2,0,8,10,11,9,3,4] [13] [] t187531 = true := by
  decide +kernel
def t187530 : CertTree := (.branch false t201976 [(2,t201977),(7,t201978)])
theorem t187530_ok : checkTreeNode 12 85 14 [1,5,0,2,11,8,10,0,9,3,4] [] [] t187530 = true := by
  dsimp only [t187530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201976_ok,t201977_ok,t201978_ok]
  decide +kernel
def t187529 : CertTree := (.conflictDup 5 7 8 11)
theorem t187529_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,12,10,13,3,4] [] [] t187529 = true := by
  decide +kernel
def t187528 : CertTree := (.conflictDup 0 5 5 8)
theorem t187528_ok : checkTreeNode 12 85 14 [1,5,13,2,9,8,12,10,0,3,4] [] [] t187528 = true := by
  decide +kernel
def t187527 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187527_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,12,10,0,3,4] [13] [] t187527 = true := by
  decide +kernel
def t187526 : CertTree := (.branch false t201974 [(2,t201975)])
theorem t187526_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,10,12,13,3,4] [] [] t187526 = true := by
  dsimp only [t187526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201974_ok,t201975_ok]
  decide +kernel
def t187525 : CertTree := (.conflictDup 0 5 5 8)
theorem t187525_ok : checkTreeNode 12 85 14 [1,5,13,2,9,8,10,12,0,3,4] [] [] t187525 = true := by
  decide +kernel
def t187524 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187524_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,10,12,0,3,4] [13] [] t187524 = true := by
  decide +kernel
def t187523 : CertTree := (.conflictDup 3 7 7 11)
theorem t187523_ok : checkTreeNode 12 85 14 [1,5,0,2,8,12,9,13,11,3,4] [] [] t187523 = true := by
  decide +kernel
def t187522 : CertTree := (.conflictDup 1 3 8 11)
theorem t187522_ok : checkTreeNode 12 85 14 [1,5,13,2,8,12,9,0,11,3,4] [] [] t187522 = true := by
  decide +kernel
def t187521 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187521_ok : checkTreeNode 12 85 14 [1,5,0,2,8,12,9,0,11,3,4] [13] [] t187521 = true := by
  decide +kernel
def t185648 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t185648_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,12,7,9,5,3] [] [] t185648 = true := by
  decide +kernel
def t185647 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t185647_ok : checkTreeNode 12 85 13 [2,4,0,12,1,10,0,7,9,5,3] [] [] t185647 = true := by
  decide +kernel
def t185646 : CertTree := (.conflictDup 1 3 7 9)
theorem t185646_ok : checkTreeNode 12 85 13 [2,4,12,0,1,10,0,7,9,5,3] [] [] t185646 = true := by
  decide +kernel
def t185645 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185645_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,0,7,9,5,3] [12] [] t185645 = true := by
  decide +kernel
def t185644 : CertTree := (.branch false t201213 [(2,t201214),(5,t201215)])
theorem t185644_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,12,7,9,5,3] [] [] t185644 = true := by
  dsimp only [t185644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201213_ok,t201214_ok,t201215_ok]
  decide +kernel
def t185643 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t185643_ok : checkTreeNode 12 85 13 [2,4,0,10,1,12,0,7,9,5,3] [] [] t185643 = true := by
  decide +kernel
def t185642 : CertTree := (.conflictDup 1 3 7 9)
theorem t185642_ok : checkTreeNode 12 85 13 [2,4,12,10,1,0,0,7,9,5,3] [] [] t185642 = true := by
  decide +kernel
def t185641 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t185641_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,0,7,9,5,3] [12] [] t185641 = true := by
  decide +kernel
def t185640 : CertTree := (.branch false t201210 [(2,t201211),(5,t201212)])
theorem t185640_ok : checkTreeNode 12 85 13 [2,4,0,11,1,0,9,7,10,5,3] [] [] t185640 = true := by
  dsimp only [t185640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201210_ok,t201211_ok,t201212_ok]
  decide +kernel
def t185639 : CertTree := (.conflictDup 4 7 8 11)
theorem t185639_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,9,7,12,5,3] [] [] t185639 = true := by
  decide +kernel
def t185638 : CertTree := (.advance 3 5 t201209)
theorem t185638_ok : checkTreeNode 12 85 13 [2,4,0,12,1,10,9,7,0,5,3] [] [] t185638 = true := by
  dsimp only [t185638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201209_ok]
  decide +kernel
def t185637 : CertTree := (.conflictDup 1 3 6 8)
theorem t185637_ok : checkTreeNode 12 85 13 [2,4,12,0,1,10,9,7,0,5,3] [] [] t185637 = true := by
  decide +kernel
def t185636 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185636_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,9,7,0,5,3] [12] [] t185636 = true := by
  decide +kernel
def t185635 : CertTree := (.branch false t201206 [(2,t201207),(5,t201208)])
theorem t185635_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,9,7,12,5,3] [] [] t185635 = true := by
  dsimp only [t185635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201206_ok,t201207_ok,t201208_ok]
  decide +kernel
def t185634 : CertTree := (.advance 4 6 t201205)
theorem t185634_ok : checkTreeNode 12 85 13 [2,4,0,10,1,12,9,7,0,5,3] [] [] t185634 = true := by
  dsimp only [t185634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201205_ok]
  decide +kernel
def t185633 : CertTree := (.conflictDup 1 3 6 8)
theorem t185633_ok : checkTreeNode 12 85 13 [2,4,12,10,1,0,9,7,0,5,3] [] [] t185633 = true := by
  decide +kernel
def t185632 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185632_ok : checkTreeNode 12 85 13 [2,4,0,10,1,0,9,7,0,5,3] [12] [] t185632 = true := by
  decide +kernel
def t185631 : CertTree := (.conflictDup 6 8 8 11)
theorem t185631_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,12,7,11,5,3] [] [] t185631 = true := by
  decide +kernel
def t185630 : CertTree := (.advance 3 5 t201204)
theorem t185630_ok : checkTreeNode 12 85 13 [2,4,0,12,1,9,0,7,11,5,3] [] [] t185630 = true := by
  dsimp only [t185630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201204_ok]
  decide +kernel
def t185629 : CertTree := (.conflictDup 1 3 8 10)
theorem t185629_ok : checkTreeNode 12 85 13 [2,4,12,0,1,9,0,7,11,5,3] [] [] t185629 = true := by
  decide +kernel
def t185628 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185628_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,0,7,11,5,3] [12] [] t185628 = true := by
  decide +kernel
def t185627 : CertTree := (.conflictDup 5 7 8 11)
theorem t185627_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,11,7,12,5,3] [] [] t185627 = true := by
  decide +kernel
def t185626 : CertTree := (.advance 3 5 t201203)
theorem t185626_ok : checkTreeNode 12 85 13 [2,4,0,12,1,9,11,7,0,5,3] [] [] t185626 = true := by
  dsimp only [t185626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201203_ok]
  decide +kernel
def t185625 : CertTree := (.conflictDup 0 3 6 8)
theorem t185625_ok : checkTreeNode 12 85 13 [2,4,12,0,1,9,11,7,0,5,3] [] [] t185625 = true := by
  decide +kernel
def t185624 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185624_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,11,7,0,5,3] [12] [] t185624 = true := by
  decide +kernel
def t185623 : CertTree := (.branch false t201199 [(2,t201200),(6,t201201),(8,t201202)])
theorem t185623_ok : checkTreeNode 12 85 13 [2,4,0,11,1,9,0,7,0,5,3] [] [] t185623 = true := by
  dsimp only [t185623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201199_ok,t201200_ok,t201201_ok,t201202_ok]
  decide +kernel
def t185622 : CertTree := (.conflictDup 0 3 8 10)
theorem t185622_ok : checkTreeNode 12 85 13 [2,4,11,0,1,9,0,7,12,5,3] [] [] t185622 = true := by
  decide +kernel
def t185621 : CertTree := (.branch false t201196 [(3,t201197),(8,t201198)])
theorem t185621_ok : checkTreeNode 12 85 13 [2,4,11,0,1,9,12,7,0,5,3] [] [] t185621 = true := by
  dsimp only [t185621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201196_ok,t201197_ok,t201198_ok]
  decide +kernel
def t185620 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185620_ok : checkTreeNode 12 85 13 [2,4,11,12,1,9,0,7,0,5,3] [] [] t185620 = true := by
  decide +kernel
def t185619 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185619_ok : checkTreeNode 12 85 13 [2,4,11,0,1,9,0,7,0,5,3] [12] [] t185619 = true := by
  decide +kernel
def t185618 : CertTree := (.conflictDup 6 8 8 11)
theorem t185618_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,12,7,11,5,3] [] [] t185618 = true := by
  decide +kernel
def t185617 : CertTree := (.advance 4 6 t201195)
theorem t185617_ok : checkTreeNode 12 85 13 [2,4,0,9,1,12,0,7,11,5,3] [] [] t185617 = true := by
  dsimp only [t185617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201195_ok]
  decide +kernel
def t185616 : CertTree := (.conflictDup 1 3 8 10)
theorem t185616_ok : checkTreeNode 12 85 13 [2,4,12,9,1,0,0,7,11,5,3] [] [] t185616 = true := by
  decide +kernel
def t185615 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t185615_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,0,7,11,5,3] [12] [] t185615 = true := by
  decide +kernel
def t185614 : CertTree := (.branch false t201192 [(2,t201193),(5,t201194)])
theorem t185614_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,11,7,12,5,3] [] [] t185614 = true := by
  dsimp only [t185614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201192_ok,t201193_ok,t201194_ok]
  decide +kernel
def t185613 : CertTree := (.advance 4 6 t201191)
theorem t185613_ok : checkTreeNode 12 85 13 [2,4,0,9,1,12,11,7,0,5,3] [] [] t185613 = true := by
  dsimp only [t185613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201191_ok]
  decide +kernel
def t185612 : CertTree := (.conflictDup 0 3 6 8)
theorem t185612_ok : checkTreeNode 12 85 13 [2,4,12,9,1,0,11,7,0,5,3] [] [] t185612 = true := by
  decide +kernel
def t185611 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185611_ok : checkTreeNode 12 85 13 [2,4,0,9,1,0,11,7,0,5,3] [12] [] t185611 = true := by
  decide +kernel
def t185610 : CertTree := (.advance 1 3 t201190)
theorem t185610_ok : checkTreeNode 12 85 13 [2,4,9,0,1,11,10,7,0,5,3] [] [] t185610 = true := by
  dsimp only [t185610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201190_ok]
  decide +kernel
def t185609 : CertTree := (.advance 1 3 t201189)
theorem t185609_ok : checkTreeNode 12 85 13 [2,4,9,0,1,10,0,7,12,5,3] [] [] t185609 = true := by
  dsimp only [t185609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201189_ok]
  decide +kernel
def t185608 : CertTree := (.advance 1 3 t201188)
theorem t185608_ok : checkTreeNode 12 85 13 [2,4,9,0,1,10,12,7,0,5,3] [] [] t185608 = true := by
  dsimp only [t185608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201188_ok]
  decide +kernel
def t185607 : CertTree := (.conflictDup 1 3 3 5)
theorem t185607_ok : checkTreeNode 12 85 13 [2,4,9,12,1,10,0,7,0,5,3] [] [] t185607 = true := by
  decide +kernel
def t185606 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185606_ok : checkTreeNode 12 85 13 [2,4,9,0,1,10,0,7,0,5,3] [12] [] t185606 = true := by
  decide +kernel
def t159994 : CertTree := (.branch false t187531 [(2,t187532),(4,t187533)])
theorem t159994_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,10,11,9,3,4] [] [] t159994 = true := by
  dsimp only [t159994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187531_ok,t187532_ok,t187533_ok]
  decide +kernel
def t159993 : CertTree := (.advance 3 5 t187530)
theorem t159993_ok : checkTreeNode 12 85 13 [1,5,0,2,11,8,10,0,9,3,4] [] [] t159993 = true := by
  dsimp only [t159993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187530_ok]
  decide +kernel
def t159992 : CertTree := (.conflictDup 3 5 8 10)
theorem t159992_ok : checkTreeNode 12 85 13 [1,5,0,2,12,8,9,10,11,3,4] [] [] t159992 = true := by
  decide +kernel
def t159991 : CertTree := (.conflictDup 0 3 8 11)
theorem t159991_ok : checkTreeNode 12 85 13 [1,5,12,2,0,8,9,10,11,3,4] [] [] t159991 = true := by
  decide +kernel
def t159990 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159990_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,9,10,11,3,4] [12] [] t159990 = true := by
  decide +kernel
def t159989 : CertTree := (.conflictDup 3 6 8 11)
theorem t159989_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,0,10,12,3,4] [] [] t159989 = true := by
  decide +kernel
def t159988 : CertTree := (.branch false t187527 [(2,t187528),(8,t187529)])
theorem t159988_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,12,10,0,3,4] [] [] t159988 = true := by
  dsimp only [t159988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187527_ok,t187528_ok,t187529_ok]
  decide +kernel
def t159987 : CertTree := (.conflictDup 1 3 4 6)
theorem t159987_ok : checkTreeNode 12 85 13 [1,5,12,2,9,8,0,10,0,3,4] [] [] t159987 = true := by
  decide +kernel
def t159986 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159986_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,0,10,0,3,4] [12] [] t159986 = true := by
  decide +kernel
def t159985 : CertTree := (.conflictDup 3 6 8 11)
theorem t159985_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,10,0,12,3,4] [] [] t159985 = true := by
  decide +kernel
def t159984 : CertTree := (.branch false t187524 [(2,t187525),(8,t187526)])
theorem t159984_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,10,12,0,3,4] [] [] t159984 = true := by
  dsimp only [t159984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187524_ok,t187525_ok,t187526_ok]
  decide +kernel
def t159983 : CertTree := (.conflictDup 0 3 5 7)
theorem t159983_ok : checkTreeNode 12 85 13 [1,5,12,2,9,8,10,0,0,3,4] [] [] t159983 = true := by
  decide +kernel
def t159982 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t159982_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,10,0,0,3,4] [12] [] t159982 = true := by
  decide +kernel
def t159981 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t159981_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,11,9,12,3,4] [] [] t159981 = true := by
  decide +kernel
def t159980 : CertTree := (.conflictDup 4 6 6 8)
theorem t159980_ok : checkTreeNode 12 85 13 [1,5,0,2,8,12,11,9,0,3,4] [] [] t159980 = true := by
  decide +kernel
def t159979 : CertTree := (.conflictDup 0 4 6 8)
theorem t159979_ok : checkTreeNode 12 85 13 [1,5,12,2,8,0,11,9,0,3,4] [] [] t159979 = true := by
  decide +kernel
def t159978 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t159978_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,11,9,0,3,4] [12] [] t159978 = true := by
  decide +kernel
def t159977 : CertTree := (.conflictDup 4 6 8 11)
theorem t159977_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,0,9,12,3,4] [] [] t159977 = true := by
  decide +kernel
def t159976 : CertTree := (.conflictDup 3 6 6 8)
theorem t159976_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,12,9,0,3,4] [] [] t159976 = true := by
  decide +kernel
def t159975 : CertTree := (.conflictDup 1 4 4 6)
theorem t159975_ok : checkTreeNode 12 85 13 [1,5,12,2,8,11,0,9,0,3,4] [] [] t159975 = true := by
  decide +kernel
def t159974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159974_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,0,9,0,3,4] [12] [] t159974 = true := by
  decide +kernel
def t159973 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t159973_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,12,11,3,4] [] [] t159973 = true := by
  decide +kernel
def t159972 : CertTree := (.branch false t187521 [(2,t187522),(7,t187523)])
theorem t159972_ok : checkTreeNode 12 85 13 [1,5,0,2,8,12,9,0,11,3,4] [] [] t159972 = true := by
  dsimp only [t159972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187521_ok,t187522_ok,t187523_ok]
  decide +kernel
def t159971 : CertTree := (.conflictDup 0 3 8 11)
theorem t159971_ok : checkTreeNode 12 85 13 [1,5,12,2,8,0,9,0,11,3,4] [] [] t159971 = true := by
  decide +kernel
def t159970 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159970_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,0,11,3,4] [12] [] t159970 = true := by
  decide +kernel
def t159969 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t159969_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,11,12,3,4] [] [] t159969 = true := by
  decide +kernel
def t159968 : CertTree := (.conflictDup 4 6 6 8)
theorem t159968_ok : checkTreeNode 12 85 13 [1,5,0,2,8,12,9,11,0,3,4] [] [] t159968 = true := by
  decide +kernel
def t159967 : CertTree := (.conflictDup 0 4 6 8)
theorem t159967_ok : checkTreeNode 12 85 13 [1,5,12,2,8,0,9,11,0,3,4] [] [] t159967 = true := by
  decide +kernel
def t159966 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t159966_ok : checkTreeNode 12 85 13 [1,5,0,2,8,0,9,11,0,3,4] [12] [] t159966 = true := by
  decide +kernel
def t159965 : CertTree := (.conflictDup 4 6 8 11)
theorem t159965_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,9,0,12,3,4] [] [] t159965 = true := by
  decide +kernel
def t159964 : CertTree := (.conflictDup 3 6 6 8)
theorem t159964_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,9,12,0,3,4] [] [] t159964 = true := by
  decide +kernel
def t159963 : CertTree := (.conflictDup 0 4 5 7)
theorem t159963_ok : checkTreeNode 12 85 13 [1,5,12,2,8,11,9,0,0,3,4] [] [] t159963 = true := by
  decide +kernel
def t159962 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t159962_ok : checkTreeNode 12 85 13 [1,5,0,2,8,11,9,0,0,3,4] [12] [] t159962 = true := by
  decide +kernel
def t156834 : CertTree := (.conflictDup 4 6 8 10)
theorem t156834_ok : checkTreeNode 12 85 12 [2,4,0,0,1,11,9,10,7,5,3] [] [] t156834 = true := by
  decide +kernel
def t156833 : CertTree := (.conflictDup 3 5 8 10)
theorem t156833_ok : checkTreeNode 12 85 12 [2,4,0,11,1,0,9,10,7,5,3] [] [] t156833 = true := by
  decide +kernel
def t156832 : CertTree := (.conflictDup 1 3 8 11)
theorem t156832_ok : checkTreeNode 12 85 12 [2,4,11,0,1,0,9,10,7,5,3] [] [] t156832 = true := by
  decide +kernel
def t156831 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t156831_ok : checkTreeNode 12 85 12 [2,4,0,0,1,0,9,10,7,5,3] [11] [] t156831 = true := by
  decide +kernel
def t156830 : CertTree := (.branch false t185645 [(2,t185646),(3,t185647),(6,t185648)])
theorem t156830_ok : checkTreeNode 12 85 12 [2,4,0,0,1,10,0,7,9,5,3] [] [] t156830 = true := by
  dsimp only [t156830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185645_ok,t185646_ok,t185647_ok,t185648_ok]
  decide +kernel
def t156829 : CertTree := (.branch false t185641 [(2,t185642),(5,t185643),(6,t185644)])
theorem t156829_ok : checkTreeNode 12 85 12 [2,4,0,10,1,0,0,7,9,5,3] [] [] t156829 = true := by
  dsimp only [t156829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185641_ok,t185642_ok,t185643_ok,t185644_ok]
  decide +kernel
def t156828 : CertTree := (.dual 9999 [(3333,p 0xd1c318818c2)] [])
theorem t156828_ok : checkTreeNode 12 85 12 [2,4,0,0,1,11,9,7,10,5,3] [] [] t156828 = true := by
  decide +kernel
def t156827 : CertTree := (.advance 3 5 t185640)
theorem t156827_ok : checkTreeNode 12 85 12 [2,4,0,11,1,0,9,7,10,5,3] [] [] t156827 = true := by
  dsimp only [t156827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185640_ok]
  decide +kernel
def t156826 : CertTree := (.conflictDup 1 3 8 10)
theorem t156826_ok : checkTreeNode 12 85 12 [2,4,11,0,1,0,9,7,10,5,3] [] [] t156826 = true := by
  decide +kernel
def t156825 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t156825_ok : checkTreeNode 12 85 12 [2,4,0,0,1,0,9,7,10,5,3] [11] [] t156825 = true := by
  decide +kernel
def t156824 : CertTree := (.branch false t185636 [(2,t185637),(3,t185638),(8,t185639)])
theorem t156824_ok : checkTreeNode 12 85 12 [2,4,0,0,1,10,9,7,0,5,3] [] [] t156824 = true := by
  dsimp only [t156824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185636_ok,t185637_ok,t185638_ok,t185639_ok]
  decide +kernel
def t156823 : CertTree := (.branch false t185632 [(2,t185633),(5,t185634),(8,t185635)])
theorem t156823_ok : checkTreeNode 12 85 12 [2,4,0,10,1,0,9,7,0,5,3] [] [] t156823 = true := by
  dsimp only [t156823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185632_ok,t185633_ok,t185634_ok,t185635_ok]
  decide +kernel
def t156822 : CertTree := (.branch false t185628 [(2,t185629),(3,t185630),(6,t185631)])
theorem t156822_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,0,7,11,5,3] [] [] t156822 = true := by
  dsimp only [t156822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185628_ok,t185629_ok,t185630_ok,t185631_ok]
  decide +kernel
def t156821 : CertTree := (.branch false t185624 [(2,t185625),(3,t185626),(8,t185627)])
theorem t156821_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,11,7,0,5,3] [] [] t156821 = true := by
  dsimp only [t156821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185624_ok,t185625_ok,t185626_ok,t185627_ok]
  decide +kernel
def t156820 : CertTree := (.advance 3 5 t185623)
theorem t156820_ok : checkTreeNode 12 85 12 [2,4,0,11,1,9,0,7,0,5,3] [] [] t156820 = true := by
  dsimp only [t156820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185623_ok]
  decide +kernel
def t156819 : CertTree := (.branch false t185619 [(3,t185620),(6,t185621),(8,t185622)])
theorem t156819_ok : checkTreeNode 12 85 12 [2,4,11,0,1,9,0,7,0,5,3] [] [] t156819 = true := by
  dsimp only [t156819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185619_ok,t185620_ok,t185621_ok,t185622_ok]
  decide +kernel
def t156818 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156818_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,0,7,0,5,3] [11] [] t156818 = true := by
  decide +kernel
def t156817 : CertTree := (.branch false t185615 [(2,t185616),(5,t185617),(6,t185618)])
theorem t156817_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,0,7,11,5,3] [] [] t156817 = true := by
  dsimp only [t156817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185615_ok,t185616_ok,t185617_ok,t185618_ok]
  decide +kernel
def t156816 : CertTree := (.branch false t185611 [(2,t185612),(5,t185613),(8,t185614)])
theorem t156816_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,11,7,0,5,3] [] [] t156816 = true := by
  dsimp only [t156816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185611_ok,t185612_ok,t185613_ok,t185614_ok]
  decide +kernel
def t156815 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c834518828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t156815_ok : checkTreeNode 12 85 12 [2,4,0,9,1,11,0,7,0,5,3] [] [] t156815 = true := by
  decide +kernel
def t156814 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t156814_ok : checkTreeNode 12 85 12 [2,4,11,9,1,0,0,7,0,5,3] [] [] t156814 = true := by
  decide +kernel
def t156813 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t156813_ok : checkTreeNode 12 85 12 [2,4,0,9,1,0,0,7,0,5,3] [11] [] t156813 = true := by
  decide +kernel
def t156812 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t156812_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,10,7,11,5,3] [] [] t156812 = true := by
  decide +kernel
def t156811 : CertTree := (.advance 4 6 t185610)
theorem t156811_ok : checkTreeNode 12 85 12 [2,4,9,0,1,11,10,7,0,5,3] [] [] t156811 = true := by
  dsimp only [t156811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185610_ok]
  decide +kernel
def t156810 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t156810_ok : checkTreeNode 12 85 12 [2,4,9,11,1,0,10,7,0,5,3] [] [] t156810 = true := by
  decide +kernel
def t156809 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156809_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,10,7,0,5,3] [11] [] t156809 = true := by
  decide +kernel
def t156808 : CertTree := (.branch false t185606 [(3,t185607),(6,t185608),(8,t185609)])
theorem t156808_ok : checkTreeNode 12 85 12 [2,4,9,0,1,10,0,7,0,5,3] [] [] t156808 = true := by
  dsimp only [t156808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185606_ok,t185607_ok,t185608_ok,t185609_ok]
  decide +kernel
def t121410 : CertTree := (.conflictDup 5 7 7 9)
theorem t121410_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,11,10,9,3,4] [] [] t121410 = true := by
  decide +kernel
def t121409 : CertTree := (.conflictDup 4 6 7 9)
theorem t121409_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,0,10,9,3,4] [] [] t121409 = true := by
  decide +kernel
def t121408 : CertTree := (.conflictDup 1 3 8 11)
theorem t121408_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,0,10,9,3,4] [] [] t121408 = true := by
  decide +kernel
def t121407 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121407_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,0,10,9,3,4] [11] [] t121407 = true := by
  decide +kernel
def t121406 : CertTree := (.advance 8 10 t159994)
theorem t121406_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,11,9,3,4] [] [] t121406 = true := by
  dsimp only [t121406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159994_ok]
  decide +kernel
def t121405 : CertTree := (.advance 8 10 t159993)
theorem t121405_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,10,0,9,3,4] [] [] t121405 = true := by
  dsimp only [t121405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159993_ok]
  decide +kernel
def t121404 : CertTree := (.conflictDup 1 3 8 11)
theorem t121404_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,10,0,9,3,4] [] [] t121404 = true := by
  decide +kernel
def t121403 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121403_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,0,9,3,4] [11] [] t121403 = true := by
  decide +kernel
def t121402 : CertTree := (.conflictDup 5 7 7 9)
theorem t121402_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,11,9,10,3,4] [] [] t121402 = true := by
  decide +kernel
def t121401 : CertTree := (.conflictDup 3 5 8 10)
theorem t121401_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,0,9,10,3,4] [] [] t121401 = true := by
  decide +kernel
def t121400 : CertTree := (.conflictDup 0 3 8 11)
theorem t121400_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,0,9,10,3,4] [] [] t121400 = true := by
  decide +kernel
def t121399 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121399_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,0,9,10,3,4] [11] [] t121399 = true := by
  decide +kernel
def t121398 : CertTree := (.conflictDup 5 7 8 11)
theorem t121398_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,9,11,3,4] [] [] t121398 = true := by
  decide +kernel
def t121397 : CertTree := (.conflictDup 4 6 6 8)
theorem t121397_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,10,9,0,3,4] [] [] t121397 = true := by
  decide +kernel
def t121396 : CertTree := (.conflictDup 0 4 6 8)
theorem t121396_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,10,9,0,3,4] [] [] t121396 = true := by
  decide +kernel
def t121395 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121395_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,9,0,3,4] [11] [] t121395 = true := by
  decide +kernel
def t121394 : CertTree := (.conflictDup 4 6 8 11)
theorem t121394_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,0,9,11,3,4] [] [] t121394 = true := by
  decide +kernel
def t121393 : CertTree := (.conflictDup 3 6 6 8)
theorem t121393_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,11,9,0,3,4] [] [] t121393 = true := by
  decide +kernel
def t121392 : CertTree := (.conflictDup 1 4 4 6)
theorem t121392_ok : checkTreeNode 12 85 12 [1,5,11,2,10,8,0,9,0,3,4] [] [] t121392 = true := by
  decide +kernel
def t121391 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121391_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,0,9,0,3,4] [11] [] t121391 = true := by
  decide +kernel
def t121390 : CertTree := (.branch false t159990 [(2,t159991),(4,t159992)])
theorem t121390_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,10,11,3,4] [] [] t121390 = true := by
  dsimp only [t121390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159990_ok,t159991_ok,t159992_ok]
  decide +kernel
def t121389 : CertTree := (.conflictDup 4 6 6 8)
theorem t121389_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,9,10,0,3,4] [] [] t121389 = true := by
  decide +kernel
def t121388 : CertTree := (.conflictDup 0 4 6 8)
theorem t121388_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,9,10,0,3,4] [] [] t121388 = true := by
  decide +kernel
def t121387 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121387_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,10,0,3,4] [11] [] t121387 = true := by
  decide +kernel
def t121386 : CertTree := (.conflictDup 4 6 8 11)
theorem t121386_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,9,0,11,3,4] [] [] t121386 = true := by
  decide +kernel
def t121385 : CertTree := (.conflictDup 3 6 6 8)
theorem t121385_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,9,11,0,3,4] [] [] t121385 = true := by
  decide +kernel
def t121384 : CertTree := (.conflictDup 0 3 5 7)
theorem t121384_ok : checkTreeNode 12 85 12 [1,5,11,2,10,8,9,0,0,3,4] [] [] t121384 = true := by
  decide +kernel
def t121383 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121383_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,9,0,0,3,4] [11] [] t121383 = true := by
  decide +kernel
def t121382 : CertTree := (.branch false t159986 [(2,t159987),(6,t159988),(8,t159989)])
theorem t121382_ok : checkTreeNode 12 85 12 [1,5,0,2,9,8,0,10,0,3,4] [] [] t121382 = true := by
  dsimp only [t121382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159986_ok,t159987_ok,t159988_ok,t159989_ok]
  decide +kernel
def t121381 : CertTree := (.branch false t159982 [(2,t159983),(7,t159984),(8,t159985)])
theorem t121381_ok : checkTreeNode 12 85 12 [1,5,0,2,9,8,10,0,0,3,4] [] [] t121381 = true := by
  dsimp only [t121381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159982_ok,t159983_ok,t159984_ok,t159985_ok]
  decide +kernel
def t121380 : CertTree := (.dual 10003 [(1429,p 0x113c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t121380_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,0,9,11,3,4] [] [] t121380 = true := by
  decide +kernel
def t121379 : CertTree := (.branch false t159978 [(2,t159979),(5,t159980),(8,t159981)])
theorem t121379_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,11,9,0,3,4] [] [] t121379 = true := by
  dsimp only [t121379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159978_ok,t159979_ok,t159980_ok,t159981_ok]
  decide +kernel
def t121378 : CertTree := (.branch false t159974 [(2,t159975),(6,t159976),(8,t159977)])
theorem t121378_ok : checkTreeNode 12 85 12 [1,5,0,2,8,11,0,9,0,3,4] [] [] t121378 = true := by
  dsimp only [t121378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159974_ok,t159975_ok,t159976_ok,t159977_ok]
  decide +kernel
def t121377 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t121377_ok : checkTreeNode 12 85 12 [1,5,11,2,8,0,0,9,0,3,4] [] [] t121377 = true := by
  decide +kernel
def t121376 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121376_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,0,9,0,3,4] [11] [] t121376 = true := by
  decide +kernel
def t121375 : CertTree := (.branch false t159970 [(2,t159971),(5,t159972),(7,t159973)])
theorem t121375_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,9,0,11,3,4] [] [] t121375 = true := by
  dsimp only [t121375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159970_ok,t159971_ok,t159972_ok,t159973_ok]
  decide +kernel
def t121374 : CertTree := (.branch false t159966 [(2,t159967),(5,t159968),(8,t159969)])
theorem t121374_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,9,11,0,3,4] [] [] t121374 = true := by
  dsimp only [t121374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159966_ok,t159967_ok,t159968_ok,t159969_ok]
  decide +kernel
def t121373 : CertTree := (.branch false t159962 [(2,t159963),(7,t159964),(8,t159965)])
theorem t121373_ok : checkTreeNode 12 85 12 [1,5,0,2,8,11,9,0,0,3,4] [] [] t121373 = true := by
  dsimp only [t121373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159962_ok,t159963_ok,t159964_ok,t159965_ok]
  decide +kernel
def t121372 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t121372_ok : checkTreeNode 12 85 12 [1,5,11,2,8,0,9,0,0,3,4] [] [] t121372 = true := by
  decide +kernel
def t121371 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121371_ok : checkTreeNode 12 85 12 [1,5,0,2,8,0,9,0,0,3,4] [11] [] t121371 = true := by
  decide +kernel
def t116837 : CertTree := (.branch false t156831 [(2,t156832),(3,t156833),(5,t156834)])
theorem t116837_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,9,10,7,5,3] [] [] t116837 = true := by
  dsimp only [t116837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156831_ok,t156832_ok,t156833_ok,t156834_ok]
  decide +kernel
def t116836 : CertTree := (.dual 8 [(1,p 0xa90838b1c318818c2),(1,p 0x890838b1c318818c2),(2,p 0x21081618c6)] [])
theorem t116836_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,9,0,7,5,3] [] [] t116836 = true := by
  decide +kernel
def t116835 : CertTree := (.dual 9999 [(769,p 0x2e520e3c731431882c518828c2),(3077,p 0x421034631418c6),(1539,p 0x4210)] [])
theorem t116835_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,9,0,7,5,3] [] [] t116835 = true := by
  decide +kernel
def t116834 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t116834_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,9,0,7,5,3] [] [] t116834 = true := by
  decide +kernel
def t116833 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116833_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,9,0,7,5,3] [10] [] t116833 = true := by
  decide +kernel
def t116832 : CertTree := (.conflictDup 6 8 8 11)
theorem t116832_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,10,7,9,5,3] [] [] t116832 = true := by
  decide +kernel
def t116831 : CertTree := (.advance 4 6 t156830)
theorem t116831_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,0,7,9,5,3] [] [] t116831 = true := by
  dsimp only [t116831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156830_ok]
  decide +kernel
def t116830 : CertTree := (.advance 3 5 t156829)
theorem t116830_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,0,7,9,5,3] [] [] t116830 = true := by
  dsimp only [t116830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156829_ok]
  decide +kernel
def t116829 : CertTree := (.conflictDup 1 3 8 10)
theorem t116829_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,0,7,9,5,3] [] [] t116829 = true := by
  decide +kernel
def t116828 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t116828_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,0,7,9,5,3] [10] [] t116828 = true := by
  decide +kernel
def t116827 : CertTree := (.branch false t156825 [(2,t156826),(3,t156827),(5,t156828)])
theorem t116827_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,9,7,10,5,3] [] [] t116827 = true := by
  dsimp only [t116827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156825_ok,t156826_ok,t156827_ok,t156828_ok]
  decide +kernel
def t116826 : CertTree := (.advance 4 6 t156824)
theorem t116826_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,9,7,0,5,3] [] [] t116826 = true := by
  dsimp only [t116826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156824_ok]
  decide +kernel
def t116825 : CertTree := (.advance 3 5 t156823)
theorem t116825_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,9,7,0,5,3] [] [] t116825 = true := by
  dsimp only [t116825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156823_ok]
  decide +kernel
def t116824 : CertTree := (.conflictDup 0 3 6 8)
theorem t116824_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,9,7,0,5,3] [] [] t116824 = true := by
  decide +kernel
def t116823 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116823_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,9,7,0,5,3] [10] [] t116823 = true := by
  decide +kernel
def t116822 : CertTree := (.branch false t156818 [(2,t156819),(3,t156820),(6,t156821),(8,t156822)])
theorem t116822_ok : checkTreeNode 12 85 11 [2,4,0,0,1,9,0,7,0,5,3] [] [] t116822 = true := by
  dsimp only [t116822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156818_ok,t156819_ok,t156820_ok,t156821_ok,t156822_ok]
  decide +kernel
def t116821 : CertTree := (.branch false t156813 [(2,t156814),(5,t156815),(6,t156816),(8,t156817)])
theorem t116821_ok : checkTreeNode 12 85 11 [2,4,0,9,1,0,0,7,0,5,3] [] [] t116821 = true := by
  dsimp only [t116821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156813_ok,t156814_ok,t156815_ok,t156816_ok,t156817_ok]
  decide +kernel
def t116820 : CertTree := (.conflictDup 0 3 8 10)
theorem t116820_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,0,7,10,5,3] [] [] t116820 = true := by
  decide +kernel
def t116819 : CertTree := (.branch false t156809 [(3,t156810),(5,t156811),(8,t156812)])
theorem t116819_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,10,7,0,5,3] [] [] t116819 = true := by
  dsimp only [t116819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156809_ok,t156810_ok,t156811_ok,t156812_ok]
  decide +kernel
def t116818 : CertTree := (.advance 4 6 t156808)
theorem t116818_ok : checkTreeNode 12 85 11 [2,4,9,0,1,10,0,7,0,5,3] [] [] t116818 = true := by
  dsimp only [t116818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156808_ok]
  decide +kernel
def t116817 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t116817_ok : checkTreeNode 12 85 11 [2,4,9,10,1,0,0,7,0,5,3] [] [] t116817 = true := by
  decide +kernel
def t116816 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116816_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,0,7,0,5,3] [10] [] t116816 = true := by
  decide +kernel
def t84403 : CertTree := (.branch false t121407 [(2,t121408),(4,t121409),(6,t121410)])
theorem t84403_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,10,9,3,4] [] [] t84403 = true := by
  dsimp only [t84403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121407_ok,t121408_ok,t121409_ok,t121410_ok]
  decide +kernel
def t84402 : CertTree := (.branch false t121403 [(2,t121404),(4,t121405),(7,t121406)])
theorem t84402_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,10,0,9,3,4] [] [] t84402 = true := by
  dsimp only [t84402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121403_ok,t121404_ok,t121405_ok,t121406_ok]
  decide +kernel
def t84401 : CertTree := (.conflictDup 3 5 8 10)
theorem t84401_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,0,0,9,3,4] [] [] t84401 = true := by
  decide +kernel
def t84400 : CertTree := (.conflictDup 0 3 8 11)
theorem t84400_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,0,0,9,3,4] [] [] t84400 = true := by
  decide +kernel
def t84399 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84399_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,0,9,3,4] [10] [] t84399 = true := by
  decide +kernel
def t84398 : CertTree := (.branch false t121399 [(2,t121400),(4,t121401),(6,t121402)])
theorem t84398_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,9,10,3,4] [] [] t84398 = true := by
  dsimp only [t84398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121399_ok,t121400_ok,t121401_ok,t121402_ok]
  decide +kernel
def t84397 : CertTree := (.branch false t121395 [(2,t121396),(4,t121397),(8,t121398)])
theorem t84397_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,10,9,0,3,4] [] [] t84397 = true := by
  dsimp only [t84397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121395_ok,t121396_ok,t121397_ok,t121398_ok]
  decide +kernel
def t84396 : CertTree := (.branch false t121391 [(2,t121392),(6,t121393),(8,t121394)])
theorem t84396_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,0,9,0,3,4] [] [] t84396 = true := by
  dsimp only [t84396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121391_ok,t121392_ok,t121393_ok,t121394_ok]
  decide +kernel
def t84395 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t84395_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,0,9,0,3,4] [] [] t84395 = true := by
  decide +kernel
def t84394 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84394_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,9,0,3,4] [10] [] t84394 = true := by
  decide +kernel
def t84393 : CertTree := (.conflictDup 5 7 8 11)
theorem t84393_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,0,10,3,4] [] [] t84393 = true := by
  decide +kernel
def t84392 : CertTree := (.branch false t121387 [(2,t121388),(4,t121389),(8,t121390)])
theorem t84392_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,10,0,3,4] [] [] t84392 = true := by
  dsimp only [t84392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121387_ok,t121388_ok,t121389_ok,t121390_ok]
  decide +kernel
def t84391 : CertTree := (.branch false t121383 [(2,t121384),(7,t121385),(8,t121386)])
theorem t84391_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,9,0,0,3,4] [] [] t84391 = true := by
  dsimp only [t84391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121383_ok,t121384_ok,t121385_ok,t121386_ok]
  decide +kernel
def t84390 : CertTree := (.conflictDup 1 4 5 7)
theorem t84390_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,9,0,0,3,4] [] [] t84390 = true := by
  decide +kernel
def t84389 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84389_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,0,0,3,4] [10] [] t84389 = true := by
  decide +kernel
def t84388 : CertTree := (.conflictDup 4 6 8 11)
theorem t84388_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,0,0,10,3,4] [] [] t84388 = true := by
  decide +kernel
def t84387 : CertTree := (.advance 3 5 t121382)
theorem t84387_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,0,10,0,3,4] [] [] t84387 = true := by
  dsimp only [t84387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121382_ok]
  decide +kernel
def t84386 : CertTree := (.advance 3 5 t121381)
theorem t84386_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,10,0,0,3,4] [] [] t84386 = true := by
  dsimp only [t84386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121381_ok]
  decide +kernel
def t84385 : CertTree := (.conflictDup 1 4 4 6)
theorem t84385_ok : checkTreeNode 12 85 11 [1,5,10,2,9,8,0,0,0,3,4] [] [] t84385 = true := by
  decide +kernel
def t84384 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t84384_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,0,0,0,3,4] [10] [] t84384 = true := by
  decide +kernel
def t84383 : CertTree := (.branch false t121376 [(2,t121377),(5,t121378),(6,t121379),(8,t121380)])
theorem t84383_ok : checkTreeNode 12 85 11 [1,5,0,2,8,0,0,9,0,3,4] [] [] t84383 = true := by
  dsimp only [t84383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121376_ok,t121377_ok,t121378_ok,t121379_ok,t121380_ok]
  decide +kernel
def t84382 : CertTree := (.branch false t121371 [(2,t121372),(5,t121373),(7,t121374),(8,t121375)])
theorem t84382_ok : checkTreeNode 12 85 11 [1,5,0,2,8,0,9,0,0,3,4] [] [] t84382 = true := by
  dsimp only [t84382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121371_ok,t121372_ok,t121373_ok,t121374_ok,t121375_ok]
  decide +kernel
def t77785 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t77785_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,9,7,5,3] [] [] t77785 = true := by
  decide +kernel
def t77784 : CertTree := (.branch false t116833 [(2,t116834),(3,t116835),(5,t116836),(7,t116837)])
theorem t77784_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,9,0,7,5,3] [] [] t77784 = true := by
  dsimp only [t77784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116833_ok,t116834_ok,t116835_ok,t116836_ok,t116837_ok]
  decide +kernel
def t77783 : CertTree := (.dual 2 [(1,p 0x111ce71618c6),(1,p 0x44739c18c6)] [])
theorem t77783_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,0,0,7,5,3] [] [] t77783 = true := by
  decide +kernel
def t77782 : CertTree := (.dual 9999 [(769,p 0x5d53c731431882c518828c2),(3077,p 0x44f34631418c6),(1539,p 0x2239ce),(769,p 0x39ce)] [])
theorem t77782_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,0,0,7,5,3] [] [] t77782 = true := by
  decide +kernel
def t77781 : CertTree := (.conflictDup 0 3 8 11)
theorem t77781_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,0,0,7,5,3] [] [] t77781 = true := by
  decide +kernel
def t77780 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t77780_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,0,7,5,3] [9] [] t77780 = true := by
  decide +kernel
def t77779 : CertTree := (.branch false t116828 [(2,t116829),(3,t116830),(5,t116831),(6,t116832)])
theorem t77779_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,7,9,5,3] [] [] t77779 = true := by
  dsimp only [t77779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116828_ok,t116829_ok,t116830_ok,t116831_ok,t116832_ok]
  decide +kernel
def t77778 : CertTree := (.branch false t116823 [(2,t116824),(3,t116825),(5,t116826),(8,t116827)])
theorem t77778_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,9,7,0,5,3] [] [] t77778 = true := by
  dsimp only [t77778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116823_ok,t116824_ok,t116825_ok,t116826_ok,t116827_ok]
  decide +kernel
def t77777 : CertTree := (.advance 4 6 t116822)
theorem t77777_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,0,7,0,5,3] [] [] t77777 = true := by
  dsimp only [t77777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116822_ok]
  decide +kernel
def t77776 : CertTree := (.advance 3 5 t116821)
theorem t77776_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,0,7,0,5,3] [] [] t77776 = true := by
  dsimp only [t77776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116821_ok]
  decide +kernel
def t77775 : CertTree := (.branch false t116816 [(3,t116817),(5,t116818),(6,t116819),(8,t116820)])
theorem t77775_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,0,7,0,5,3] [] [] t77775 = true := by
  dsimp only [t77775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116816_ok,t116817_ok,t116818_ok,t116819_ok,t116820_ok]
  decide +kernel
def t77774 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77774_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,7,0,5,3] [9] [] t77774 = true := by
  decide +kernel
def t48434 : CertTree := (.branch false t84399 [(2,t84400),(4,t84401),(6,t84402),(7,t84403)])
theorem t48434_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,0,9,3,4] [] [] t48434 = true := by
  dsimp only [t48434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84399_ok,t84400_ok,t84401_ok,t84402_ok,t84403_ok]
  decide +kernel
def t48433 : CertTree := (.branch false t84394 [(2,t84395),(4,t84396),(6,t84397),(8,t84398)])
theorem t48433_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,9,0,3,4] [] [] t48433 = true := by
  dsimp only [t48433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84394_ok,t84395_ok,t84396_ok,t84397_ok,t84398_ok]
  decide +kernel
def t48432 : CertTree := (.branch false t84389 [(2,t84390),(4,t84391),(7,t84392),(8,t84393)])
theorem t48432_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,9,0,0,3,4] [] [] t48432 = true := by
  dsimp only [t48432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84389_ok,t84390_ok,t84391_ok,t84392_ok,t84393_ok]
  decide +kernel
def t48431 : CertTree := (.branch false t84384 [(2,t84385),(6,t84386),(7,t84387),(8,t84388)])
theorem t48431_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,0,0,0,3,4] [] [] t48431 = true := by
  dsimp only [t48431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84384_ok,t84385_ok,t84386_ok,t84387_ok,t84388_ok]
  decide +kernel
def t48430 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t48430_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,0,0,0,3,4] [] [] t48430 = true := by
  decide +kernel
def t48429 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48429_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,0,0,3,4] [9] [] t48429 = true := by
  decide +kernel
def t48428 : CertTree := (.dual 2 [(1,p 0x113c631820c6),(1,p 0x89e318c)] [])
theorem t48428_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,0,0,9,3,4] [] [] t48428 = true := by
  decide +kernel
def t48427 : CertTree := (.advance 3 5 t84383)
theorem t48427_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,0,9,0,3,4] [] [] t48427 = true := by
  dsimp only [t48427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84383_ok]
  decide +kernel
def t48426 : CertTree := (.advance 3 5 t84382)
theorem t48426_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,9,0,0,3,4] [] [] t48426 = true := by
  dsimp only [t48426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84382_ok]
  decide +kernel
def t48425 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t48425_ok : checkTreeNode 12 85 10 [1,5,0,2,8,9,0,0,0,3,4] [] [] t48425 = true := by
  decide +kernel
def t48424 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t48424_ok : checkTreeNode 12 85 10 [1,5,9,2,8,0,0,0,0,3,4] [] [] t48424 = true := by
  decide +kernel
def t48423 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t48423_ok : checkTreeNode 12 85 10 [1,5,0,2,8,0,0,0,0,3,4] [9] [] t48423 = true := by
  decide +kernel
def t42167 : CertTree := (.branch false t77780 [(2,t77781),(3,t77782),(5,t77783),(6,t77784),(7,t77785)])
theorem t42167_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,0,7,5,3] [] [] t42167 = true := by
  dsimp only [t42167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77780_ok,t77781_ok,t77782_ok,t77783_ok,t77784_ok,t77785_ok]
  decide +kernel
def t42166 : CertTree := (.branch false t77774 [(2,t77775),(3,t77776),(5,t77777),(6,t77778),(8,t77779)])
theorem t42166_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,7,0,5,3] [] [] t42166 = true := by
  dsimp only [t42166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77774_ok,t77775_ok,t77776_ok,t77777_ok,t77778_ok,t77779_ok]
  decide +kernel
def t24859 : CertTree := (.branch false t48429 [(2,t48430),(4,t48431),(6,t48432),(7,t48433),(8,t48434)])
theorem t24859_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,0,0,0,3,4] [] [] t24859 = true := by
  dsimp only [t24859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48429_ok,t48430_ok,t48431_ok,t48432_ok,t48433_ok,t48434_ok]
  decide +kernel
def t24858 : CertTree := (.branch false t48423 [(2,t48424),(5,t48425),(6,t48426),(7,t48427),(8,t48428)])
theorem t24858_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,0,0,0,3,4] [] [] t24858 = true := by
  dsimp only [t24858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48423_ok,t48424_ok,t48425_ok,t48426_ok,t48427_ok,t48428_ok]
  decide +kernel
def t24857 : CertTree := (.dual 10000 [(64,p 0x175d344f18a40c51852882942),(1019,p 0x5d74d13c62902946),(63,p 0x5d34d13c62902946),(128,p 0x2e9a289e2948),(382,p 0x2e8a279a2948),(446,p 0x9a279a314a),(382,p 0x2279a294a)] [])
theorem t24857_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,0,0,0,3,4] [] [] t24857 = true := by
  decide +kernel
def t24856 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24856_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,0,0,3,4] [8] [] t24856 = true := by
  decide +kernel
def t20955 : CertTree := (.advance 9 11 t42167)
theorem t20955_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,0,7,5,3] [] [] t20955 = true := by
  dsimp only [t20955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42167_ok]
  decide +kernel
def t20954 : CertTree := (.advance 9 11 t42166)
theorem t20954_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,7,0,5,3] [] [] t20954 = true := by
  dsimp only [t20954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42166_ok]
  decide +kernel
end Pure12L85
