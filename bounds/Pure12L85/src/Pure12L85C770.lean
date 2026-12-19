import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210402 : CertTree := (.conflictDup 1 4 8 11)
theorem t210402_ok : checkTreeNode 12 85 17 [1,9,8,4,11,14,6,7,16,2,3] [] [] t210402 = true := by
  decide +kernel
def t210401 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210401_ok : checkTreeNode 12 85 17 [1,9,8,4,11,14,6,7,0,2,3] [16] [] t210401 = true := by
  decide +kernel
def t208848 : CertTree := (.branch false t210401 [(8,t210402)])
theorem t208848_ok : checkTreeNode 12 85 16 [1,9,8,4,11,14,6,7,0,2,3] [] [] t208848 = true := by
  dsimp only [t208848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210401_ok,t210402_ok]
  decide +kernel
def t203629 : CertTree := (.conflictDup 2 5 7 10)
theorem t203629_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,6,7,14,2,3] [] [] t203629 = true := by
  decide +kernel
def t203628 : CertTree := (.advance 3 5 t208848)
theorem t203628_ok : checkTreeNode 12 85 15 [1,9,8,4,11,14,6,7,0,2,3] [] [] t203628 = true := by
  dsimp only [t203628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208848_ok]
  decide +kernel
def t203627 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203627_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,6,7,0,2,3] [14] [] t203627 = true := by
  decide +kernel
def t203626 : CertTree := (.conflictDup 3 6 8 11)
theorem t203626_ok : checkTreeNode 12 85 15 [1,9,0,4,8,7,6,11,14,2,3] [] [] t203626 = true := by
  decide +kernel
def t203625 : CertTree := (.conflictDup 0 3 5 8)
theorem t203625_ok : checkTreeNode 12 85 15 [1,9,14,4,8,7,6,11,0,2,3] [] [] t203625 = true := by
  decide +kernel
def t203624 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203624_ok : checkTreeNode 12 85 15 [1,9,0,4,8,7,6,11,0,2,3] [14] [] t203624 = true := by
  decide +kernel
def t203623 : CertTree := (.conflictDup 3 6 7 10)
theorem t203623_ok : checkTreeNode 12 85 15 [1,8,0,4,7,14,6,13,10,2,3] [] [] t203623 = true := by
  decide +kernel
def t203622 : CertTree := (.conflictDup 2 5 7 10)
theorem t203622_ok : checkTreeNode 12 85 15 [1,8,14,4,7,0,6,13,10,2,3] [] [] t203622 = true := by
  decide +kernel
def t203621 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203621_ok : checkTreeNode 12 85 15 [1,8,0,4,7,0,6,13,10,2,3] [14] [] t203621 = true := by
  decide +kernel
def t203620 : CertTree := (.conflictDup 4 7 7 10)
theorem t203620_ok : checkTreeNode 12 85 15 [1,8,0,4,7,13,6,14,10,2,3] [] [] t203620 = true := by
  decide +kernel
def t203619 : CertTree := (.conflictDup 1 4 4 7)
theorem t203619_ok : checkTreeNode 12 85 15 [1,8,14,4,7,13,6,0,10,2,3] [] [] t203619 = true := by
  decide +kernel
def t203618 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203618_ok : checkTreeNode 12 85 15 [1,8,0,4,7,13,6,0,10,2,3] [14] [] t203618 = true := by
  decide +kernel
def t203617 : CertTree := (.conflictDup 0 4 7 10)
theorem t203617_ok : checkTreeNode 12 85 15 [1,8,13,4,7,0,6,14,10,2,3] [] [] t203617 = true := by
  decide +kernel
def t203616 : CertTree := (.conflictDup 1 3 4 6)
theorem t203616_ok : checkTreeNode 12 85 15 [1,8,13,4,7,14,6,0,10,2,3] [] [] t203616 = true := by
  decide +kernel
def t203615 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203615_ok : checkTreeNode 12 85 15 [1,8,13,4,7,0,6,0,10,2,3] [14] [] t203615 = true := by
  decide +kernel
def t191187 : CertTree := (.branch false t203627 [(5,t203628),(8,t203629)])
theorem t191187_ok : checkTreeNode 12 85 14 [1,9,8,4,11,0,6,7,0,2,3] [] [] t191187 = true := by
  dsimp only [t191187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203627_ok,t203628_ok,t203629_ok]
  decide +kernel
def t191186 : CertTree := (.branch false t203624 [(2,t203625),(8,t203626)])
theorem t191186_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,6,11,0,2,3] [] [] t191186 = true := by
  dsimp only [t191186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203624_ok,t203625_ok,t203626_ok]
  decide +kernel
def t191185 : CertTree := (.conflictDup 6 8 8 11)
theorem t191185_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,6,12,13,2,3] [] [] t191185 = true := by
  decide +kernel
def t191184 : CertTree := (.conflictDup 1 4 5 8)
theorem t191184_ok : checkTreeNode 12 85 14 [1,9,13,4,7,8,6,12,0,2,3] [] [] t191184 = true := by
  decide +kernel
def t191183 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191183_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,6,12,0,2,3] [13] [] t191183 = true := by
  decide +kernel
def t191182 : CertTree := (.branch false t203621 [(2,t203622),(5,t203623)])
theorem t191182_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,6,13,10,2,3] [] [] t191182 = true := by
  dsimp only [t191182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203621_ok,t203622_ok,t203623_ok]
  decide +kernel
def t191181 : CertTree := (.branch false t203618 [(2,t203619),(7,t203620)])
theorem t191181_ok : checkTreeNode 12 85 14 [1,8,0,4,7,13,6,0,10,2,3] [] [] t191181 = true := by
  dsimp only [t191181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203618_ok,t203619_ok,t203620_ok]
  decide +kernel
def t191180 : CertTree := (.branch false t203615 [(5,t203616),(7,t203617)])
theorem t191180_ok : checkTreeNode 12 85 14 [1,8,13,4,7,0,6,0,10,2,3] [] [] t191180 = true := by
  dsimp only [t191180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203615_ok,t203616_ok,t203617_ok]
  decide +kernel
def t191179 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t191179_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,6,0,10,2,3] [13] [] t191179 = true := by
  decide +kernel
def t191178 : CertTree := (.conflictDup 3 6 7 10)
theorem t191178_ok : checkTreeNode 12 85 14 [1,8,0,4,7,13,6,10,12,2,3] [] [] t191178 = true := by
  decide +kernel
def t191177 : CertTree := (.conflictDup 2 4 8 11)
theorem t191177_ok : checkTreeNode 12 85 14 [1,8,13,4,7,0,6,10,12,2,3] [] [] t191177 = true := by
  decide +kernel
def t191176 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191176_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,6,10,12,2,3] [13] [] t191176 = true := by
  decide +kernel
def t191175 : CertTree := (.conflictDup 5 7 8 11)
theorem t191175_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,6,10,13,2,3] [] [] t191175 = true := by
  decide +kernel
def t191174 : CertTree := (.conflictDup 1 4 4 7)
theorem t191174_ok : checkTreeNode 12 85 14 [1,8,13,4,7,12,6,10,0,2,3] [] [] t191174 = true := by
  decide +kernel
def t191173 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191173_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,6,10,0,2,3] [13] [] t191173 = true := by
  decide +kernel
def t191172 : CertTree := (.conflictDup 6 8 8 11)
theorem t191172_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,6,12,13,2,3] [] [] t191172 = true := by
  decide +kernel
def t191171 : CertTree := (.conflictDup 2 4 4 6)
theorem t191171_ok : checkTreeNode 12 85 14 [1,8,13,4,7,10,6,12,0,2,3] [] [] t191171 = true := by
  decide +kernel
def t191170 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191170_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,6,12,0,2,3] [13] [] t191170 = true := by
  decide +kernel
def t191169 : CertTree := (.conflictDup 5 7 8 11)
theorem t191169_ok : checkTreeNode 12 85 14 [1,9,7,4,0,12,6,8,13,2,3] [] [] t191169 = true := by
  decide +kernel
def t191168 : CertTree := (.conflictDup 0 3 3 5)
theorem t191168_ok : checkTreeNode 12 85 14 [1,9,7,4,13,12,6,8,0,2,3] [] [] t191168 = true := by
  decide +kernel
def t191167 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191167_ok : checkTreeNode 12 85 14 [1,9,7,4,0,12,6,8,0,2,3] [13] [] t191167 = true := by
  decide +kernel
def t166434 : CertTree := (.conflictDup 5 7 8 10)
theorem t166434_ok : checkTreeNode 12 85 13 [1,9,0,4,11,8,6,7,12,2,3] [] [] t166434 = true := by
  decide +kernel
def t166433 : CertTree := (.conflictDup 1 3 5 8)
theorem t166433_ok : checkTreeNode 12 85 13 [1,9,12,4,11,8,6,7,0,2,3] [] [] t166433 = true := by
  decide +kernel
def t166432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166432_ok : checkTreeNode 12 85 13 [1,9,0,4,11,8,6,7,0,2,3] [12] [] t166432 = true := by
  decide +kernel
def t166431 : CertTree := (.advance 6 8 t191187)
theorem t166431_ok : checkTreeNode 12 85 13 [1,9,8,4,11,0,6,7,0,2,3] [] [] t166431 = true := by
  dsimp only [t166431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191187_ok]
  decide +kernel
def t166430 : CertTree := (.conflictDup 4 6 7 10)
theorem t166430_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,6,7,12,2,3] [] [] t166430 = true := by
  decide +kernel
def t166429 : CertTree := (.conflictDup 2 4 5 7)
theorem t166429_ok : checkTreeNode 12 85 13 [1,8,12,4,11,10,6,7,0,2,3] [] [] t166429 = true := by
  decide +kernel
def t166428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166428_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,6,7,0,2,3] [12] [] t166428 = true := by
  decide +kernel
def t166427 : CertTree := (.conflictDup 5 7 8 11)
theorem t166427_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,6,7,12,2,3] [] [] t166427 = true := by
  decide +kernel
def t166426 : CertTree := (.conflictDup 1 4 5 8)
theorem t166426_ok : checkTreeNode 12 85 13 [1,8,12,4,10,11,6,7,0,2,3] [] [] t166426 = true := by
  decide +kernel
def t166425 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166425_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,6,7,0,2,3] [12] [] t166425 = true := by
  decide +kernel
def t166424 : CertTree := (.conflictDup 3 5 8 10)
theorem t166424_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,6,7,12,2,3] [] [] t166424 = true := by
  decide +kernel
def t166423 : CertTree := (.conflictDup 2 5 5 8)
theorem t166423_ok : checkTreeNode 12 85 13 [1,8,11,4,10,12,6,7,0,2,3] [] [] t166423 = true := by
  decide +kernel
def t166422 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166422_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,6,7,0,2,3] [12] [] t166422 = true := by
  decide +kernel
def t166421 : CertTree := (.conflictDup 5 7 8 11)
theorem t166421_ok : checkTreeNode 12 85 13 [1,8,10,4,0,11,6,7,12,2,3] [] [] t166421 = true := by
  decide +kernel
def t166420 : CertTree := (.conflictDup 0 4 4 6)
theorem t166420_ok : checkTreeNode 12 85 13 [1,8,10,4,12,11,6,7,0,2,3] [] [] t166420 = true := by
  decide +kernel
def t166419 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166419_ok : checkTreeNode 12 85 13 [1,8,10,4,0,11,6,7,0,2,3] [12] [] t166419 = true := by
  decide +kernel
def t166418 : CertTree := (.conflictDup 2 4 8 10)
theorem t166418_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,6,7,12,2,3] [] [] t166418 = true := by
  decide +kernel
def t166417 : CertTree := (.conflictDup 2 5 5 8)
theorem t166417_ok : checkTreeNode 12 85 13 [1,8,10,4,11,12,6,7,0,2,3] [] [] t166417 = true := by
  decide +kernel
def t166416 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166416_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,6,7,0,2,3] [12] [] t166416 = true := by
  decide +kernel
def t166415 : CertTree := (.conflictDup 6 8 8 10)
theorem t166415_ok : checkTreeNode 12 85 13 [1,9,0,4,11,7,6,8,12,2,3] [] [] t166415 = true := by
  decide +kernel
def t166414 : CertTree := (.conflictDup 1 3 5 8)
theorem t166414_ok : checkTreeNode 12 85 13 [1,9,12,4,11,7,6,8,0,2,3] [] [] t166414 = true := by
  decide +kernel
def t166413 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166413_ok : checkTreeNode 12 85 13 [1,9,0,4,11,7,6,8,0,2,3] [12] [] t166413 = true := by
  decide +kernel
def t166412 : CertTree := (.advance 5 7 t191186)
theorem t166412_ok : checkTreeNode 12 85 13 [1,9,0,4,8,7,6,11,0,2,3] [] [] t166412 = true := by
  dsimp only [t166412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191186_ok]
  decide +kernel
def t166411 : CertTree := (.conflictDup 4 7 7 10)
theorem t166411_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,6,10,12,2,3] [] [] t166411 = true := by
  decide +kernel
def t166410 : CertTree := (.conflictDup 2 4 6 8)
theorem t166410_ok : checkTreeNode 12 85 13 [1,8,12,4,11,7,6,10,0,2,3] [] [] t166410 = true := by
  decide +kernel
def t166409 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166409_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,6,10,0,2,3] [12] [] t166409 = true := by
  decide +kernel
def t166408 : CertTree := (.conflictDup 6 8 8 11)
theorem t166408_ok : checkTreeNode 12 85 13 [1,8,10,4,0,7,6,11,12,2,3] [] [] t166408 = true := by
  decide +kernel
def t166407 : CertTree := (.conflictDup 0 3 4 6)
theorem t166407_ok : checkTreeNode 12 85 13 [1,8,10,4,12,7,6,11,0,2,3] [] [] t166407 = true := by
  decide +kernel
def t166406 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166406_ok : checkTreeNode 12 85 13 [1,8,10,4,0,7,6,11,0,2,3] [12] [] t166406 = true := by
  decide +kernel
def t166405 : CertTree := (.conflictDup 5 7 8 10)
theorem t166405_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,6,0,12,2,3] [] [] t166405 = true := by
  decide +kernel
def t166404 : CertTree := (.branch false t191183 [(2,t191184),(8,t191185)])
theorem t166404_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,6,12,0,2,3] [] [] t166404 = true := by
  dsimp only [t166404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191183_ok,t191184_ok,t191185_ok]
  decide +kernel
def t166403 : CertTree := (.conflictDup 1 3 4 7)
theorem t166403_ok : checkTreeNode 12 85 13 [1,9,12,4,7,8,6,0,0,2,3] [] [] t166403 = true := by
  decide +kernel
def t166402 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166402_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,6,0,0,2,3] [12] [] t166402 = true := by
  decide +kernel
def t166401 : CertTree := (.branch false t191179 [(2,t191180),(5,t191181),(7,t191182)])
theorem t166401_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,6,0,10,2,3] [] [] t166401 = true := by
  dsimp only [t166401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191179_ok,t191180_ok,t191181_ok,t191182_ok]
  decide +kernel
def t166400 : CertTree := (.branch false t191176 [(2,t191177),(5,t191178)])
theorem t166400_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,6,10,12,2,3] [] [] t166400 = true := by
  dsimp only [t166400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191176_ok,t191177_ok,t191178_ok]
  decide +kernel
def t166399 : CertTree := (.branch false t191173 [(2,t191174),(8,t191175)])
theorem t166399_ok : checkTreeNode 12 85 13 [1,8,0,4,7,12,6,10,0,2,3] [] [] t166399 = true := by
  dsimp only [t166399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191173_ok,t191174_ok,t191175_ok]
  decide +kernel
def t166398 : CertTree := (.conflictDup 2 4 6 8)
theorem t166398_ok : checkTreeNode 12 85 13 [1,8,12,4,7,0,6,10,0,2,3] [] [] t166398 = true := by
  decide +kernel
def t166397 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166397_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,6,10,0,2,3] [12] [] t166397 = true := by
  decide +kernel
def t166396 : CertTree := (.conflictDup 4 6 8 11)
theorem t166396_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,6,0,12,2,3] [] [] t166396 = true := by
  decide +kernel
def t166395 : CertTree := (.branch false t191170 [(2,t191171),(8,t191172)])
theorem t166395_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,6,12,0,2,3] [] [] t166395 = true := by
  dsimp only [t166395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191170_ok,t191171_ok,t191172_ok]
  decide +kernel
def t166394 : CertTree := (.conflictDup 2 4 5 7)
theorem t166394_ok : checkTreeNode 12 85 13 [1,8,12,4,7,10,6,0,0,2,3] [] [] t166394 = true := by
  decide +kernel
def t166393 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166393_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,6,0,0,2,3] [12] [] t166393 = true := by
  decide +kernel
def t166392 : CertTree := (.conflictDup 0 3 8 11)
theorem t166392_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,6,8,12,2,3] [] [] t166392 = true := by
  decide +kernel
def t166391 : CertTree := (.branch false t191167 [(4,t191168),(8,t191169)])
theorem t166391_ok : checkTreeNode 12 85 13 [1,9,7,4,0,12,6,8,0,2,3] [] [] t166391 = true := by
  dsimp only [t166391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191167_ok,t191168_ok,t191169_ok]
  decide +kernel
def t166390 : CertTree := (.conflictDup 1 3 3 5)
theorem t166390_ok : checkTreeNode 12 85 13 [1,9,7,4,12,0,6,8,0,2,3] [] [] t166390 = true := by
  decide +kernel
def t166389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t166389_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,6,8,0,2,3] [12] [] t166389 = true := by
  decide +kernel
def t130461 : CertTree := (.conflictDup 6 8 8 10)
theorem t130461_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,6,7,11,2,3] [] [] t130461 = true := by
  decide +kernel
def t130460 : CertTree := (.branch false t166432 [(2,t166433),(8,t166434)])
theorem t130460_ok : checkTreeNode 12 85 12 [1,9,0,4,11,8,6,7,0,2,3] [] [] t130460 = true := by
  dsimp only [t130460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166432_ok,t166433_ok,t166434_ok]
  decide +kernel
def t130459 : CertTree := (.conflictDup 0 3 5 8)
theorem t130459_ok : checkTreeNode 12 85 12 [1,9,11,4,0,8,6,7,0,2,3] [] [] t130459 = true := by
  decide +kernel
def t130458 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130458_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,6,7,0,2,3] [11] [] t130458 = true := by
  decide +kernel
def t130457 : CertTree := (.conflictDup 6 8 8 10)
theorem t130457_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,6,7,11,2,3] [] [] t130457 = true := by
  decide +kernel
def t130456 : CertTree := (.conflictDup 1 3 5 7)
theorem t130456_ok : checkTreeNode 12 85 12 [1,9,8,4,0,11,6,7,0,2,3] [] [] t130456 = true := by
  decide +kernel
def t130455 : CertTree := (.advance 2 4 t166431)
theorem t130455_ok : checkTreeNode 12 85 12 [1,9,8,4,11,0,6,7,0,2,3] [] [] t130455 = true := by
  dsimp only [t130455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166431_ok]
  decide +kernel
def t130454 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t130454_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,6,7,0,2,3] [11] [] t130454 = true := by
  decide +kernel
def t130453 : CertTree := (.conflictDup 5 7 8 11)
theorem t130453_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,6,7,11,2,3] [] [] t130453 = true := by
  decide +kernel
def t130452 : CertTree := (.branch false t166428 [(2,t166429),(8,t166430)])
theorem t130452_ok : checkTreeNode 12 85 12 [1,8,0,4,11,10,6,7,0,2,3] [] [] t130452 = true := by
  dsimp only [t130452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166428_ok,t166429_ok,t166430_ok]
  decide +kernel
def t130451 : CertTree := (.conflictDup 1 4 5 8)
theorem t130451_ok : checkTreeNode 12 85 12 [1,8,11,4,0,10,6,7,0,2,3] [] [] t130451 = true := by
  decide +kernel
def t130450 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130450_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,6,7,0,2,3] [11] [] t130450 = true := by
  decide +kernel
def t130449 : CertTree := (.conflictDup 6 8 8 10)
theorem t130449_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,6,7,11,2,3] [] [] t130449 = true := by
  decide +kernel
def t130448 : CertTree := (.branch false t166425 [(2,t166426),(8,t166427)])
theorem t130448_ok : checkTreeNode 12 85 12 [1,8,0,4,10,11,6,7,0,2,3] [] [] t130448 = true := by
  dsimp only [t130448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166425_ok,t166426_ok,t166427_ok]
  decide +kernel
def t130447 : CertTree := (.branch false t166422 [(5,t166423),(8,t166424)])
theorem t130447_ok : checkTreeNode 12 85 12 [1,8,11,4,10,0,6,7,0,2,3] [] [] t130447 = true := by
  dsimp only [t130447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166422_ok,t166423_ok,t166424_ok]
  decide +kernel
def t130446 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130446_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,6,7,0,2,3] [11] [] t130446 = true := by
  decide +kernel
def t130445 : CertTree := (.conflictDup 6 8 8 10)
theorem t130445_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,6,7,11,2,3] [] [] t130445 = true := by
  decide +kernel
def t130444 : CertTree := (.branch false t166419 [(4,t166420),(8,t166421)])
theorem t130444_ok : checkTreeNode 12 85 12 [1,8,10,4,0,11,6,7,0,2,3] [] [] t130444 = true := by
  dsimp only [t130444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166419_ok,t166420_ok,t166421_ok]
  decide +kernel
def t130443 : CertTree := (.branch false t166416 [(5,t166417),(8,t166418)])
theorem t130443_ok : checkTreeNode 12 85 12 [1,8,10,4,11,0,6,7,0,2,3] [] [] t130443 = true := by
  dsimp only [t130443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166416_ok,t166417_ok,t166418_ok]
  decide +kernel
def t130442 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t130442_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,6,7,0,2,3] [11] [] t130442 = true := by
  decide +kernel
def t130441 : CertTree := (.conflictDup 5 7 8 10)
theorem t130441_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,6,8,11,2,3] [] [] t130441 = true := by
  decide +kernel
def t130440 : CertTree := (.branch false t166413 [(2,t166414),(8,t166415)])
theorem t130440_ok : checkTreeNode 12 85 12 [1,9,0,4,11,7,6,8,0,2,3] [] [] t130440 = true := by
  dsimp only [t130440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166413_ok,t166414_ok,t166415_ok]
  decide +kernel
def t130439 : CertTree := (.conflictDup 0 3 5 8)
theorem t130439_ok : checkTreeNode 12 85 12 [1,9,11,4,0,7,6,8,0,2,3] [] [] t130439 = true := by
  decide +kernel
def t130438 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130438_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,6,8,0,2,3] [11] [] t130438 = true := by
  decide +kernel
def t130437 : CertTree := (.conflictDup 5 7 8 10)
theorem t130437_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,6,0,11,2,3] [] [] t130437 = true := by
  decide +kernel
def t130436 : CertTree := (.advance 3 5 t166412)
theorem t130436_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,6,11,0,2,3] [] [] t130436 = true := by
  dsimp only [t130436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166412_ok]
  decide +kernel
def t130435 : CertTree := (.conflictDup 0 3 4 7)
theorem t130435_ok : checkTreeNode 12 85 12 [1,9,11,4,8,7,6,0,0,2,3] [] [] t130435 = true := by
  decide +kernel
def t130434 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130434_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,6,0,0,2,3] [11] [] t130434 = true := by
  decide +kernel
def t130433 : CertTree := (.conflictDup 5 7 8 10)
theorem t130433_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,6,0,11,2,3] [] [] t130433 = true := by
  decide +kernel
def t130432 : CertTree := (.conflictDup 1 3 6 8)
theorem t130432_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,6,11,0,2,3] [] [] t130432 = true := by
  decide +kernel
def t130431 : CertTree := (.conflictDup 0 3 4 6)
theorem t130431_ok : checkTreeNode 12 85 12 [1,9,8,4,11,7,6,0,0,2,3] [] [] t130431 = true := by
  decide +kernel
def t130430 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t130430_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,6,0,0,2,3] [11] [] t130430 = true := by
  decide +kernel
def t130429 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t130429_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,6,11,10,2,3] [] [] t130429 = true := by
  decide +kernel
def t130428 : CertTree := (.conflictDup 3 5 8 11)
theorem t130428_ok : checkTreeNode 12 85 12 [1,8,0,4,11,7,6,0,10,2,3] [] [] t130428 = true := by
  decide +kernel
def t130427 : CertTree := (.conflictDup 2 4 8 11)
theorem t130427_ok : checkTreeNode 12 85 12 [1,8,11,4,0,7,6,0,10,2,3] [] [] t130427 = true := by
  decide +kernel
def t130426 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t130426_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,6,0,10,2,3] [11] [] t130426 = true := by
  decide +kernel
def t130425 : CertTree := (.conflictDup 6 8 8 11)
theorem t130425_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,6,10,11,2,3] [] [] t130425 = true := by
  decide +kernel
def t130424 : CertTree := (.branch false t166409 [(2,t166410),(8,t166411)])
theorem t130424_ok : checkTreeNode 12 85 12 [1,8,0,4,11,7,6,10,0,2,3] [] [] t130424 = true := by
  dsimp only [t130424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166409_ok,t166410_ok,t166411_ok]
  decide +kernel
def t130423 : CertTree := (.conflictDup 1 4 5 8)
theorem t130423_ok : checkTreeNode 12 85 12 [1,8,11,4,0,7,6,10,0,2,3] [] [] t130423 = true := by
  decide +kernel
def t130422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130422_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,6,10,0,2,3] [11] [] t130422 = true := by
  decide +kernel
def t130421 : CertTree := (.conflictDup 5 7 8 10)
theorem t130421_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,6,0,11,2,3] [] [] t130421 = true := by
  decide +kernel
def t130420 : CertTree := (.conflictDup 4 6 6 8)
theorem t130420_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,6,11,0,2,3] [] [] t130420 = true := by
  decide +kernel
def t130419 : CertTree := (.conflictDup 1 4 4 7)
theorem t130419_ok : checkTreeNode 12 85 12 [1,8,11,4,10,7,6,0,0,2,3] [] [] t130419 = true := by
  decide +kernel
def t130418 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130418_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,6,0,0,2,3] [11] [] t130418 = true := by
  decide +kernel
def t130417 : CertTree := (.conflictDup 5 7 8 10)
theorem t130417_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,6,0,11,2,3] [] [] t130417 = true := by
  decide +kernel
def t130416 : CertTree := (.branch false t166406 [(4,t166407),(8,t166408)])
theorem t130416_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,6,11,0,2,3] [] [] t130416 = true := by
  dsimp only [t130416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166406_ok,t166407_ok,t166408_ok]
  decide +kernel
def t130415 : CertTree := (.conflictDup 1 3 4 6)
theorem t130415_ok : checkTreeNode 12 85 12 [1,8,10,4,11,7,6,0,0,2,3] [] [] t130415 = true := by
  decide +kernel
def t130414 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t130414_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,6,0,0,2,3] [11] [] t130414 = true := by
  decide +kernel
def t130413 : CertTree := (.branch false t166402 [(2,t166403),(7,t166404),(8,t166405)])
theorem t130413_ok : checkTreeNode 12 85 12 [1,9,0,4,7,8,6,0,0,2,3] [] [] t130413 = true := by
  dsimp only [t130413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166402_ok,t166403_ok,t166404_ok,t166405_ok]
  decide +kernel
def t130412 : CertTree := (.advance 8 10 t166401)
theorem t130412_ok : checkTreeNode 12 85 12 [1,8,0,4,7,0,6,0,10,2,3] [] [] t130412 = true := by
  dsimp only [t130412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166401_ok]
  decide +kernel
def t130411 : CertTree := (.branch false t166397 [(2,t166398),(5,t166399),(8,t166400)])
theorem t130411_ok : checkTreeNode 12 85 12 [1,8,0,4,7,0,6,10,0,2,3] [] [] t130411 = true := by
  dsimp only [t130411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166397_ok,t166398_ok,t166399_ok,t166400_ok]
  decide +kernel
def t130410 : CertTree := (.branch false t166393 [(2,t166394),(7,t166395),(8,t166396)])
theorem t130410_ok : checkTreeNode 12 85 12 [1,8,0,4,7,10,6,0,0,2,3] [] [] t130410 = true := by
  dsimp only [t130410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166393_ok,t166394_ok,t166395_ok,t166396_ok]
  decide +kernel
def t130409 : CertTree := (.branch false t166389 [(4,t166390),(5,t166391),(8,t166392)])
theorem t130409_ok : checkTreeNode 12 85 12 [1,9,7,4,0,0,6,8,0,2,3] [] [] t130409 = true := by
  dsimp only [t130409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166389_ok,t166390_ok,t166391_ok,t166392_ok]
  decide +kernel
def t92712 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t92712_ok : checkTreeNode 12 85 11 [1,0,0,4,0,8,6,10,7,2,3] [] [] t92712 = true := by
  decide +kernel
def t92711 : CertTree := (.conflictDup 3 5 5 7)
theorem t92711_ok : checkTreeNode 12 85 11 [1,0,0,4,10,8,6,0,7,2,3] [] [] t92711 = true := by
  decide +kernel
def t92710 : CertTree := (.conflictDup 2 4 5 7)
theorem t92710_ok : checkTreeNode 12 85 11 [1,0,10,4,0,8,6,0,7,2,3] [] [] t92710 = true := by
  decide +kernel
def t92709 : CertTree := (.dual 1 [(1,p 0x10840529418c6)] [])
theorem t92709_ok : checkTreeNode 12 85 11 [1,10,0,4,0,8,6,0,7,2,3] [] [] t92709 = true := by
  decide +kernel
def t92708 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t92708_ok : checkTreeNode 12 85 11 [1,0,0,4,0,8,6,0,7,2,3] [10] [] t92708 = true := by
  decide +kernel
def t92707 : CertTree := (.branch false t130458 [(2,t130459),(4,t130460),(8,t130461)])
theorem t92707_ok : checkTreeNode 12 85 11 [1,9,0,4,0,8,6,7,0,2,3] [] [] t92707 = true := by
  dsimp only [t92707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130458_ok,t130459_ok,t130460_ok,t130461_ok]
  decide +kernel
def t92706 : CertTree := (.conflictDup 5 7 8 11)
theorem t92706_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,6,7,10,2,3] [] [] t92706 = true := by
  decide +kernel
def t92705 : CertTree := (.conflictDup 2 5 5 8)
theorem t92705_ok : checkTreeNode 12 85 11 [1,0,8,4,10,9,6,7,0,2,3] [] [] t92705 = true := by
  decide +kernel
def t92704 : CertTree := (.conflictDup 1 4 5 8)
theorem t92704_ok : checkTreeNode 12 85 11 [1,10,8,4,0,9,6,7,0,2,3] [] [] t92704 = true := by
  decide +kernel
def t92703 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92703_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,6,7,0,2,3] [10] [] t92703 = true := by
  decide +kernel
def t92702 : CertTree := (.branch false t130454 [(4,t130455),(5,t130456),(8,t130457)])
theorem t92702_ok : checkTreeNode 12 85 11 [1,9,8,4,0,0,6,7,0,2,3] [] [] t92702 = true := by
  dsimp only [t92702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130454_ok,t130455_ok,t130456_ok,t130457_ok]
  decide +kernel
def t92701 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t92701_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,6,7,10,2,3] [] [] t92701 = true := by
  decide +kernel
def t92700 : CertTree := (.branch false t130450 [(2,t130451),(4,t130452),(8,t130453)])
theorem t92700_ok : checkTreeNode 12 85 11 [1,8,0,4,0,10,6,7,0,2,3] [] [] t92700 = true := by
  dsimp only [t92700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130450_ok,t130451_ok,t130452_ok,t130453_ok]
  decide +kernel
def t92699 : CertTree := (.branch false t130446 [(2,t130447),(5,t130448),(8,t130449)])
theorem t92699_ok : checkTreeNode 12 85 11 [1,8,0,4,10,0,6,7,0,2,3] [] [] t92699 = true := by
  dsimp only [t92699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130446_ok,t130447_ok,t130448_ok,t130449_ok]
  decide +kernel
def t92698 : CertTree := (.branch false t130442 [(4,t130443),(5,t130444),(8,t130445)])
theorem t92698_ok : checkTreeNode 12 85 11 [1,8,10,4,0,0,6,7,0,2,3] [] [] t92698 = true := by
  dsimp only [t92698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130442_ok,t130443_ok,t130444_ok,t130445_ok]
  decide +kernel
def t92697 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t92697_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,6,7,0,2,3] [10] [] t92697 = true := by
  decide +kernel
def t92696 : CertTree := (.branch false t130438 [(2,t130439),(4,t130440),(8,t130441)])
theorem t92696_ok : checkTreeNode 12 85 11 [1,9,0,4,0,7,6,8,0,2,3] [] [] t92696 = true := by
  dsimp only [t92696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130438_ok,t130439_ok,t130440_ok,t130441_ok]
  decide +kernel
def t92695 : CertTree := (.branch false t130434 [(2,t130435),(7,t130436),(8,t130437)])
theorem t92695_ok : checkTreeNode 12 85 11 [1,9,0,4,8,7,6,0,0,2,3] [] [] t92695 = true := by
  dsimp only [t92695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130434_ok,t130435_ok,t130436_ok,t130437_ok]
  decide +kernel
def t92694 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92694_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,6,10,9,2,3] [] [] t92694 = true := by
  decide +kernel
def t92693 : CertTree := (.conflictDup 3 5 8 11)
theorem t92693_ok : checkTreeNode 12 85 11 [1,0,8,4,10,7,6,0,9,2,3] [] [] t92693 = true := by
  decide +kernel
def t92692 : CertTree := (.conflictDup 0 2 8 10)
theorem t92692_ok : checkTreeNode 12 85 11 [1,10,8,4,0,7,6,0,9,2,3] [] [] t92692 = true := by
  decide +kernel
def t92691 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t92691_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,6,0,9,2,3] [10] [] t92691 = true := by
  decide +kernel
def t92690 : CertTree := (.conflictDup 6 8 8 11)
theorem t92690_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,6,9,10,2,3] [] [] t92690 = true := by
  decide +kernel
def t92689 : CertTree := (.conflictDup 2 5 5 8)
theorem t92689_ok : checkTreeNode 12 85 11 [1,0,8,4,10,7,6,9,0,2,3] [] [] t92689 = true := by
  decide +kernel
def t92688 : CertTree := (.conflictDup 1 4 5 8)
theorem t92688_ok : checkTreeNode 12 85 11 [1,10,8,4,0,7,6,9,0,2,3] [] [] t92688 = true := by
  decide +kernel
def t92687 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92687_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,6,9,0,2,3] [10] [] t92687 = true := by
  decide +kernel
def t92686 : CertTree := (.branch false t130430 [(4,t130431),(7,t130432),(8,t130433)])
theorem t92686_ok : checkTreeNode 12 85 11 [1,9,8,4,0,7,6,0,0,2,3] [] [] t92686 = true := by
  dsimp only [t92686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130430_ok,t130431_ok,t130432_ok,t130433_ok]
  decide +kernel
def t92685 : CertTree := (.branch false t130426 [(2,t130427),(4,t130428),(7,t130429)])
theorem t92685_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,6,0,10,2,3] [] [] t92685 = true := by
  dsimp only [t92685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130426_ok,t130427_ok,t130428_ok,t130429_ok]
  decide +kernel
def t92684 : CertTree := (.branch false t130422 [(2,t130423),(4,t130424),(8,t130425)])
theorem t92684_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,6,10,0,2,3] [] [] t92684 = true := by
  dsimp only [t92684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130422_ok,t130423_ok,t130424_ok,t130425_ok]
  decide +kernel
def t92683 : CertTree := (.branch false t130418 [(2,t130419),(7,t130420),(8,t130421)])
theorem t92683_ok : checkTreeNode 12 85 11 [1,8,0,4,10,7,6,0,0,2,3] [] [] t92683 = true := by
  dsimp only [t92683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130418_ok,t130419_ok,t130420_ok,t130421_ok]
  decide +kernel
def t92682 : CertTree := (.branch false t130414 [(4,t130415),(7,t130416),(8,t130417)])
theorem t92682_ok : checkTreeNode 12 85 11 [1,8,10,4,0,7,6,0,0,2,3] [] [] t92682 = true := by
  dsimp only [t92682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130414_ok,t130415_ok,t130416_ok,t130417_ok]
  decide +kernel
def t92681 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t92681_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,6,0,0,2,3] [10] [] t92681 = true := by
  decide +kernel
def t92680 : CertTree := (.advance 3 5 t130413)
theorem t92680_ok : checkTreeNode 12 85 11 [1,9,0,4,7,8,6,0,0,2,3] [] [] t92680 = true := by
  dsimp only [t92680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130413_ok]
  decide +kernel
def t92679 : CertTree := (.advance 3 5 t130412)
theorem t92679_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,6,0,10,2,3] [] [] t92679 = true := by
  dsimp only [t92679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130412_ok]
  decide +kernel
def t92678 : CertTree := (.advance 3 5 t130411)
theorem t92678_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,6,10,0,2,3] [] [] t92678 = true := by
  dsimp only [t92678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130411_ok]
  decide +kernel
def t92677 : CertTree := (.advance 3 5 t130410)
theorem t92677_ok : checkTreeNode 12 85 11 [1,8,0,4,7,10,6,0,0,2,3] [] [] t92677 = true := by
  dsimp only [t92677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130410_ok]
  decide +kernel
def t92676 : CertTree := (.dual 8 [(1,p 0x175ca41c88e62873103186)] [])
theorem t92676_ok : checkTreeNode 12 85 11 [1,8,10,4,7,0,6,0,0,2,3] [] [] t92676 = true := by
  decide +kernel
def t92675 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92675_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,6,0,0,2,3] [10] [] t92675 = true := by
  decide +kernel
def t92674 : CertTree := (.conflictDup 5 7 8 11)
theorem t92674_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,6,8,10,2,3] [] [] t92674 = true := by
  decide +kernel
def t92673 : CertTree := (.conflictDup 3 5 6 8)
theorem t92673_ok : checkTreeNode 12 85 11 [1,0,7,4,10,9,6,8,0,2,3] [] [] t92673 = true := by
  decide +kernel
def t92672 : CertTree := (.conflictDup 0 2 2 4)
theorem t92672_ok : checkTreeNode 12 85 11 [1,10,7,4,0,9,6,8,0,2,3] [] [] t92672 = true := by
  decide +kernel
def t92671 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92671_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,6,8,0,2,3] [10] [] t92671 = true := by
  decide +kernel
def t92670 : CertTree := (.advance 2 4 t130409)
theorem t92670_ok : checkTreeNode 12 85 11 [1,9,7,4,0,0,6,8,0,2,3] [] [] t92670 = true := by
  dsimp only [t92670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130409_ok]
  decide +kernel
def t92669 : CertTree := (.conflictDup 6 8 8 11)
theorem t92669_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,6,9,10,2,3] [] [] t92669 = true := by
  decide +kernel
def t92668 : CertTree := (.conflictDup 3 5 5 7)
theorem t92668_ok : checkTreeNode 12 85 11 [1,0,7,4,10,8,6,9,0,2,3] [] [] t92668 = true := by
  decide +kernel
def t92667 : CertTree := (.conflictDup 0 2 2 4)
theorem t92667_ok : checkTreeNode 12 85 11 [1,10,7,4,0,8,6,9,0,2,3] [] [] t92667 = true := by
  decide +kernel
def t92666 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92666_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,6,9,0,2,3] [10] [] t92666 = true := by
  decide +kernel
def t56190 : CertTree := (.branch false t92708 [(1,t92709),(2,t92710),(4,t92711),(7,t92712)])
theorem t56190_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,6,0,7,2,3] [] [] t56190 = true := by
  dsimp only [t56190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92708_ok,t92709_ok,t92710_ok,t92711_ok,t92712_ok]
  decide +kernel
def t56189 : CertTree := (.conflictDup 5 7 8 11)
theorem t56189_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,6,7,9,2,3] [] [] t56189 = true := by
  decide +kernel
def t56188 : CertTree := (.conflictDup 3 5 6 8)
theorem t56188_ok : checkTreeNode 12 85 10 [1,0,0,4,9,8,6,7,0,2,3] [] [] t56188 = true := by
  decide +kernel
def t56187 : CertTree := (.conflictDup 2 4 6 8)
theorem t56187_ok : checkTreeNode 12 85 10 [1,0,9,4,0,8,6,7,0,2,3] [] [] t56187 = true := by
  decide +kernel
def t56186 : CertTree := (.advance 0 2 t92707)
theorem t56186_ok : checkTreeNode 12 85 10 [1,9,0,4,0,8,6,7,0,2,3] [] [] t56186 = true := by
  dsimp only [t56186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92707_ok]
  decide +kernel
def t56185 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56185_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,6,7,0,2,3] [9] [] t56185 = true := by
  decide +kernel
def t56184 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56184_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,6,7,9,2,3] [] [] t56184 = true := by
  decide +kernel
def t56183 : CertTree := (.branch false t92703 [(1,t92704),(4,t92705),(8,t92706)])
theorem t56183_ok : checkTreeNode 12 85 10 [1,0,8,4,0,9,6,7,0,2,3] [] [] t56183 = true := by
  dsimp only [t56183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92703_ok,t92704_ok,t92705_ok,t92706_ok]
  decide +kernel
def t56182 : CertTree := (.conflictDup 3 5 6 8)
theorem t56182_ok : checkTreeNode 12 85 10 [1,0,8,4,9,0,6,7,0,2,3] [] [] t56182 = true := by
  decide +kernel
def t56181 : CertTree := (.advance 0 2 t92702)
theorem t56181_ok : checkTreeNode 12 85 10 [1,9,8,4,0,0,6,7,0,2,3] [] [] t56181 = true := by
  dsimp only [t56181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92702_ok]
  decide +kernel
def t56180 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56180_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,6,7,0,2,3] [9] [] t56180 = true := by
  decide +kernel
def t56179 : CertTree := (.branch false t92697 [(2,t92698),(4,t92699),(5,t92700),(8,t92701)])
theorem t56179_ok : checkTreeNode 12 85 10 [1,8,0,4,0,0,6,7,0,2,3] [] [] t56179 = true := by
  dsimp only [t56179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92697_ok,t92698_ok,t92699_ok,t92700_ok,t92701_ok]
  decide +kernel
def t56178 : CertTree := (.conflictDup 6 8 8 11)
theorem t56178_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,6,8,9,2,3] [] [] t56178 = true := by
  decide +kernel
def t56177 : CertTree := (.conflictDup 3 5 5 7)
theorem t56177_ok : checkTreeNode 12 85 10 [1,0,0,4,9,7,6,8,0,2,3] [] [] t56177 = true := by
  decide +kernel
def t56176 : CertTree := (.conflictDup 2 4 5 7)
theorem t56176_ok : checkTreeNode 12 85 10 [1,0,9,4,0,7,6,8,0,2,3] [] [] t56176 = true := by
  decide +kernel
def t56175 : CertTree := (.advance 0 2 t92696)
theorem t56175_ok : checkTreeNode 12 85 10 [1,9,0,4,0,7,6,8,0,2,3] [] [] t56175 = true := by
  dsimp only [t56175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92696_ok]
  decide +kernel
def t56174 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56174_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,6,8,0,2,3] [9] [] t56174 = true := by
  decide +kernel
def t56173 : CertTree := (.dual 40 [(2,p 0x2e5a0e2d061082884107962882),(9,p 0x842048a1082),(3,p 0x21080a1082)] [])
theorem t56173_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,6,0,9,2,3] [] [] t56173 = true := by
  decide +kernel
def t56172 : CertTree := (.conflictDup 4 6 6 8)
theorem t56172_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,6,9,0,2,3] [] [] t56172 = true := by
  decide +kernel
def t56171 : CertTree := (.conflictDup 2 4 5 7)
theorem t56171_ok : checkTreeNode 12 85 10 [1,0,9,4,8,7,6,0,0,2,3] [] [] t56171 = true := by
  decide +kernel
def t56170 : CertTree := (.advance 0 2 t92695)
theorem t56170_ok : checkTreeNode 12 85 10 [1,9,0,4,8,7,6,0,0,2,3] [] [] t56170 = true := by
  dsimp only [t56170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92695_ok]
  decide +kernel
def t56169 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56169_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,6,0,0,2,3] [9] [] t56169 = true := by
  decide +kernel
def t56168 : CertTree := (.branch false t92691 [(1,t92692),(4,t92693),(7,t92694)])
theorem t56168_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,6,0,9,2,3] [] [] t56168 = true := by
  dsimp only [t56168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92691_ok,t92692_ok,t92693_ok,t92694_ok]
  decide +kernel
def t56167 : CertTree := (.branch false t92687 [(1,t92688),(4,t92689),(8,t92690)])
theorem t56167_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,6,9,0,2,3] [] [] t56167 = true := by
  dsimp only [t56167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92687_ok,t92688_ok,t92689_ok,t92690_ok]
  decide +kernel
def t56166 : CertTree := (.conflictDup 3 5 5 7)
theorem t56166_ok : checkTreeNode 12 85 10 [1,0,8,4,9,7,6,0,0,2,3] [] [] t56166 = true := by
  decide +kernel
def t56165 : CertTree := (.advance 0 2 t92686)
theorem t56165_ok : checkTreeNode 12 85 10 [1,9,8,4,0,7,6,0,0,2,3] [] [] t56165 = true := by
  dsimp only [t56165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92686_ok]
  decide +kernel
def t56164 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56164_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,6,0,0,2,3] [9] [] t56164 = true := by
  decide +kernel
def t56163 : CertTree := (.branch false t92681 [(2,t92682),(4,t92683),(7,t92684),(8,t92685)])
theorem t56163_ok : checkTreeNode 12 85 10 [1,8,0,4,0,7,6,0,0,2,3] [] [] t56163 = true := by
  dsimp only [t56163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92681_ok,t92682_ok,t92683_ok,t92684_ok,t92685_ok]
  decide +kernel
def t56162 : CertTree := (.dual 11 [(1,p 0x99062873106962882),(1,p 0x631838a1082)] [])
theorem t56162_ok : checkTreeNode 12 85 10 [1,0,0,4,7,0,6,9,8,2,3] [] [] t56162 = true := by
  decide +kernel
def t56161 : CertTree := (.dual 40 [(2,p 0x2e5a0e2d061082884107962882),(9,p 0x842048a1082),(3,p 0x21080a1082)] [])
theorem t56161_ok : checkTreeNode 12 85 10 [1,0,0,4,7,9,6,0,8,2,3] [] [] t56161 = true := by
  decide +kernel
def t56160 : CertTree := (.conflictDup 2 4 8 11)
theorem t56160_ok : checkTreeNode 12 85 10 [1,0,9,4,7,0,6,0,8,2,3] [] [] t56160 = true := by
  decide +kernel
def t56159 : CertTree := (.conflictDup 0 2 8 10)
theorem t56159_ok : checkTreeNode 12 85 10 [1,9,0,4,7,0,6,0,8,2,3] [] [] t56159 = true := by
  decide +kernel
def t56158 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t56158_ok : checkTreeNode 12 85 10 [1,0,0,4,7,0,6,0,8,2,3] [9] [] t56158 = true := by
  decide +kernel
def t56157 : CertTree := (.conflictDup 5 7 8 11)
theorem t56157_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,6,0,9,2,3] [] [] t56157 = true := by
  decide +kernel
def t56156 : CertTree := (.conflictDup 4 6 6 8)
theorem t56156_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,6,9,0,2,3] [] [] t56156 = true := by
  decide +kernel
def t56155 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56155_ok : checkTreeNode 12 85 10 [1,0,9,4,7,8,6,0,0,2,3] [] [] t56155 = true := by
  decide +kernel
def t56154 : CertTree := (.advance 0 2 t92680)
theorem t56154_ok : checkTreeNode 12 85 10 [1,9,0,4,7,8,6,0,0,2,3] [] [] t56154 = true := by
  dsimp only [t56154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92680_ok]
  decide +kernel
def t56153 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56153_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,6,0,0,2,3] [9] [] t56153 = true := by
  decide +kernel
def t56152 : CertTree := (.branch false t92675 [(2,t92676),(5,t92677),(7,t92678),(8,t92679)])
theorem t56152_ok : checkTreeNode 12 85 10 [1,8,0,4,7,0,6,0,0,2,3] [] [] t56152 = true := by
  dsimp only [t56152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92675_ok,t92676_ok,t92677_ok,t92678_ok,t92679_ok]
  decide +kernel
def t56151 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56151_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,6,9,8,2,3] [] [] t56151 = true := by
  decide +kernel
def t56150 : CertTree := (.dual 9998 [(833,p 0x2e5a0e21061e394818a3122082),(834,p 0x10840b14a40a1082),(1666,p 0x421014a50a1082)] [])
theorem t56150_ok : checkTreeNode 12 85 10 [1,0,7,4,0,9,6,0,8,2,3] [] [] t56150 = true := by
  decide +kernel
def t56149 : CertTree := (.conflictDup 3 5 8 11)
theorem t56149_ok : checkTreeNode 12 85 10 [1,0,7,4,9,0,6,0,8,2,3] [] [] t56149 = true := by
  decide +kernel
def t56148 : CertTree := (.conflictDup 0 2 8 10)
theorem t56148_ok : checkTreeNode 12 85 10 [1,9,7,4,0,0,6,0,8,2,3] [] [] t56148 = true := by
  decide +kernel
def t56147 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t56147_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,6,0,8,2,3] [9] [] t56147 = true := by
  decide +kernel
def t56146 : CertTree := (.conflictDup 6 8 8 11)
theorem t56146_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,6,8,9,2,3] [] [] t56146 = true := by
  decide +kernel
def t56145 : CertTree := (.branch false t92671 [(1,t92672),(4,t92673),(8,t92674)])
theorem t56145_ok : checkTreeNode 12 85 10 [1,0,7,4,0,9,6,8,0,2,3] [] [] t56145 = true := by
  dsimp only [t56145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92671_ok,t92672_ok,t92673_ok,t92674_ok]
  decide +kernel
def t56144 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56144_ok : checkTreeNode 12 85 10 [1,0,7,4,9,0,6,8,0,2,3] [] [] t56144 = true := by
  decide +kernel
def t56143 : CertTree := (.advance 0 2 t92670)
theorem t56143_ok : checkTreeNode 12 85 10 [1,9,7,4,0,0,6,8,0,2,3] [] [] t56143 = true := by
  dsimp only [t56143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92670_ok]
  decide +kernel
def t56142 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56142_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,6,8,0,2,3] [9] [] t56142 = true := by
  decide +kernel
def t56141 : CertTree := (.conflictDup 5 7 8 11)
theorem t56141_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,6,0,9,2,3] [] [] t56141 = true := by
  decide +kernel
def t56140 : CertTree := (.branch false t92666 [(1,t92667),(4,t92668),(8,t92669)])
theorem t56140_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,6,9,0,2,3] [] [] t56140 = true := by
  dsimp only [t56140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92666_ok,t92667_ok,t92668_ok,t92669_ok]
  decide +kernel
def t56139 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56139_ok : checkTreeNode 12 85 10 [1,0,7,4,9,8,6,0,0,2,3] [] [] t56139 = true := by
  decide +kernel
def t56138 : CertTree := (.dual 10000 [(3333,p 0x5d121071a2948),(3334,p 0x4210)] [])
theorem t56138_ok : checkTreeNode 12 85 10 [1,9,7,4,0,8,6,0,0,2,3] [] [] t56138 = true := by
  decide +kernel
def t56137 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56137_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,6,0,0,2,3] [9] [] t56137 = true := by
  decide +kernel
def t30065 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30065_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,8,7,2,3] [] [] t30065 = true := by
  decide +kernel
def t30064 : CertTree := (.advance 8 10 t56190)
theorem t30064_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,6,0,7,2,3] [] [] t30064 = true := by
  dsimp only [t30064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56190_ok]
  decide +kernel
def t30063 : CertTree := (.conflictDup 3 5 8 11)
theorem t30063_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,6,0,7,2,3] [] [] t30063 = true := by
  decide +kernel
def t30062 : CertTree := (.conflictDup 2 4 8 11)
theorem t30062_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,6,0,7,2,3] [] [] t30062 = true := by
  decide +kernel
def t30061 : CertTree := (.conflictDup 0 2 8 10)
theorem t30061_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,6,0,7,2,3] [] [] t30061 = true := by
  decide +kernel
def t30060 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t30060_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,0,7,2,3] [8] [] t30060 = true := by
  decide +kernel
def t30059 : CertTree := (.conflictDup 6 8 8 11)
theorem t30059_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,7,8,2,3] [] [] t30059 = true := by
  decide +kernel
def t30058 : CertTree := (.branch false t56185 [(1,t56186),(2,t56187),(4,t56188),(8,t56189)])
theorem t30058_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,6,7,0,2,3] [] [] t30058 = true := by
  dsimp only [t30058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56185_ok,t56186_ok,t56187_ok,t56188_ok,t56189_ok]
  decide +kernel
def t30057 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30057_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,6,7,0,2,3] [] [] t30057 = true := by
  decide +kernel
def t30056 : CertTree := (.branch false t56180 [(1,t56181),(4,t56182),(5,t56183),(8,t56184)])
theorem t30056_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,6,7,0,2,3] [] [] t30056 = true := by
  dsimp only [t30056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56180_ok,t56181_ok,t56182_ok,t56183_ok,t56184_ok]
  decide +kernel
def t30055 : CertTree := (.advance 0 2 t56179)
theorem t30055_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,6,7,0,2,3] [] [] t30055 = true := by
  dsimp only [t30055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56179_ok]
  decide +kernel
def t30054 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30054_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,7,0,2,3] [8] [] t30054 = true := by
  decide +kernel
def t30053 : CertTree := (.conflictDup 5 7 8 11)
theorem t30053_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,6,0,8,2,3] [] [] t30053 = true := by
  decide +kernel
def t30052 : CertTree := (.branch false t56174 [(1,t56175),(2,t56176),(4,t56177),(8,t56178)])
theorem t30052_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,6,8,0,2,3] [] [] t30052 = true := by
  dsimp only [t30052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56174_ok,t56175_ok,t56176_ok,t56177_ok,t56178_ok]
  decide +kernel
def t30051 : CertTree := (.branch false t56169 [(1,t56170),(2,t56171),(7,t56172),(8,t56173)])
theorem t30051_ok : checkTreeNode 12 85 9 [1,0,0,4,8,7,6,0,0,2,3] [] [] t30051 = true := by
  dsimp only [t30051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56169_ok,t56170_ok,t56171_ok,t56172_ok,t56173_ok]
  decide +kernel
def t30050 : CertTree := (.branch false t56164 [(1,t56165),(4,t56166),(7,t56167),(8,t56168)])
theorem t30050_ok : checkTreeNode 12 85 9 [1,0,8,4,0,7,6,0,0,2,3] [] [] t30050 = true := by
  dsimp only [t30050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56164_ok,t56165_ok,t56166_ok,t56167_ok,t56168_ok]
  decide +kernel
def t30049 : CertTree := (.advance 0 2 t56163)
theorem t30049_ok : checkTreeNode 12 85 9 [1,8,0,4,0,7,6,0,0,2,3] [] [] t30049 = true := by
  dsimp only [t30049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56163_ok]
  decide +kernel
def t30048 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t30048_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,6,0,0,2,3] [8] [] t30048 = true := by
  decide +kernel
def t30047 : CertTree := (.branch false t56158 [(1,t56159),(2,t56160),(5,t56161),(7,t56162)])
theorem t30047_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,6,0,8,2,3] [] [] t30047 = true := by
  dsimp only [t30047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56158_ok,t56159_ok,t56160_ok,t56161_ok,t56162_ok]
  decide +kernel
def t30046 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30046_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,6,8,0,2,3] [] [] t30046 = true := by
  decide +kernel
def t30045 : CertTree := (.branch false t56153 [(1,t56154),(2,t56155),(7,t56156),(8,t56157)])
theorem t30045_ok : checkTreeNode 12 85 9 [1,0,0,4,7,8,6,0,0,2,3] [] [] t30045 = true := by
  dsimp only [t30045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56153_ok,t56154_ok,t56155_ok,t56156_ok,t56157_ok]
  decide +kernel
def t30044 : CertTree := (.dual 9999 [(1000,p 0xbae5a0e44731439881cc3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t30044_ok : checkTreeNode 12 85 9 [1,0,8,4,7,0,6,0,0,2,3] [] [] t30044 = true := by
  decide +kernel
def t30043 : CertTree := (.advance 0 2 t56152)
theorem t30043_ok : checkTreeNode 12 85 9 [1,8,0,4,7,0,6,0,0,2,3] [] [] t30043 = true := by
  dsimp only [t30043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56152_ok]
  decide +kernel
def t30042 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t30042_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,6,0,0,2,3] [8] [] t30042 = true := by
  decide +kernel
def t30041 : CertTree := (.branch false t56147 [(1,t56148),(4,t56149),(5,t56150),(7,t56151)])
theorem t30041_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,6,0,8,2,3] [] [] t30041 = true := by
  dsimp only [t30041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56147_ok,t56148_ok,t56149_ok,t56150_ok,t56151_ok]
  decide +kernel
def t30040 : CertTree := (.branch false t56142 [(1,t56143),(4,t56144),(5,t56145),(8,t56146)])
theorem t30040_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,6,8,0,2,3] [] [] t30040 = true := by
  dsimp only [t30040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56142_ok,t56143_ok,t56144_ok,t56145_ok,t56146_ok]
  decide +kernel
def t30039 : CertTree := (.branch false t56137 [(1,t56138),(4,t56139),(7,t56140),(8,t56141)])
theorem t30039_ok : checkTreeNode 12 85 9 [1,0,7,4,0,8,6,0,0,2,3] [] [] t30039 = true := by
  dsimp only [t30039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56137_ok,t56138_ok,t56139_ok,t56140_ok,t56141_ok]
  decide +kernel
def t30038 : CertTree := (.dual 9999 [(1000,p 0xbae5a0e44731439881cc3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t30038_ok : checkTreeNode 12 85 9 [1,0,7,4,8,0,6,0,0,2,3] [] [] t30038 = true := by
  decide +kernel
def t30037 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t30037_ok : checkTreeNode 12 85 9 [1,8,7,4,0,0,6,0,0,2,3] [] [] t30037 = true := by
  decide +kernel
def t30036 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t30036_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,6,0,0,2,3] [8] [] t30036 = true := by
  decide +kernel
def t15235 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t15235_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,6,0,2,3] [7] [] t15235 = true := by
  decide +kernel
def t15234 : CertTree := (.branch false t30060 [(1,t30061),(2,t30062),(4,t30063),(5,t30064),(7,t30065)])
theorem t15234_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,6,0,7,2,3] [] [] t15234 = true := by
  dsimp only [t15234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30060_ok,t30061_ok,t30062_ok,t30063_ok,t30064_ok,t30065_ok]
  decide +kernel
def t15233 : CertTree := (.branch false t30054 [(1,t30055),(2,t30056),(4,t30057),(5,t30058),(8,t30059)])
theorem t15233_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,6,7,0,2,3] [] [] t15233 = true := by
  dsimp only [t15233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30054_ok,t30055_ok,t30056_ok,t30057_ok,t30058_ok,t30059_ok]
  decide +kernel
def t15232 : CertTree := (.branch false t30048 [(1,t30049),(2,t30050),(4,t30051),(7,t30052),(8,t30053)])
theorem t15232_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,6,0,0,2,3] [] [] t15232 = true := by
  dsimp only [t15232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30048_ok,t30049_ok,t30050_ok,t30051_ok,t30052_ok,t30053_ok]
  decide +kernel
def t15231 : CertTree := (.branch false t30042 [(1,t30043),(2,t30044),(5,t30045),(7,t30046),(8,t30047)])
theorem t15231_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,6,0,0,2,3] [] [] t15231 = true := by
  dsimp only [t15231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30042_ok,t30043_ok,t30044_ok,t30045_ok,t30046_ok,t30047_ok]
  decide +kernel
def t15230 : CertTree := (.branch false t30036 [(1,t30037),(4,t30038),(5,t30039),(7,t30040),(8,t30041)])
theorem t15230_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,6,0,0,2,3] [] [] t15230 = true := by
  dsimp only [t15230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30036_ok,t30037_ok,t30038_ok,t30039_ok,t30040_ok,t30041_ok]
  decide +kernel
end Pure12L85
