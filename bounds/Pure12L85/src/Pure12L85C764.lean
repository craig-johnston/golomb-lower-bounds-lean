import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210340 : CertTree := (.conflictDup 0 4 8 11)
theorem t210340_ok : checkTreeNode 12 85 17 [1,3,9,11,7,14,5,10,16,2,6] [] [] t210340 = true := by
  decide +kernel
def t210339 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210339_ok : checkTreeNode 12 85 17 [1,3,9,11,7,14,5,10,0,2,6] [16] [] t210339 = true := by
  decide +kernel
def t208719 : CertTree := (.branch false t210339 [(8,t210340)])
theorem t208719_ok : checkTreeNode 12 85 16 [1,3,9,11,7,14,5,10,0,2,6] [] [] t208719 = true := by
  dsimp only [t208719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210339_ok,t210340_ok]
  decide +kernel
def t203144 : CertTree := (.conflictDup 0 4 7 9)
theorem t203144_ok : checkTreeNode 12 85 15 [1,3,9,11,7,0,5,10,14,2,6] [] [] t203144 = true := by
  decide +kernel
def t203143 : CertTree := (.advance 6 8 t208719)
theorem t203143_ok : checkTreeNode 12 85 15 [1,3,9,11,7,14,5,10,0,2,6] [] [] t203143 = true := by
  dsimp only [t203143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208719_ok]
  decide +kernel
def t203142 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203142_ok : checkTreeNode 12 85 15 [1,3,9,11,7,0,5,10,0,2,6] [14] [] t203142 = true := by
  decide +kernel
def t190258 : CertTree := (.conflictDup 5 7 8 10)
theorem t190258_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,5,7,13,2,6] [] [] t190258 = true := by
  decide +kernel
def t190257 : CertTree := (.conflictDup 2 4 4 7)
theorem t190257_ok : checkTreeNode 12 85 14 [1,3,13,11,9,10,5,7,0,2,6] [] [] t190257 = true := by
  decide +kernel
def t190256 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190256_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,5,7,0,2,6] [13] [] t190256 = true := by
  decide +kernel
def t190255 : CertTree := (.conflictDup 4 6 7 9)
theorem t190255_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,5,7,13,2,6] [] [] t190255 = true := by
  decide +kernel
def t190254 : CertTree := (.conflictDup 2 4 5 8)
theorem t190254_ok : checkTreeNode 12 85 14 [1,3,13,10,9,11,5,7,0,2,6] [] [] t190254 = true := by
  decide +kernel
def t190253 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190253_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,5,7,0,2,6] [13] [] t190253 = true := by
  decide +kernel
def t190252 : CertTree := (.conflictDup 2 4 8 11)
theorem t190252_ok : checkTreeNode 12 85 14 [1,3,11,10,9,0,5,7,13,2,6] [] [] t190252 = true := by
  decide +kernel
def t190251 : CertTree := (.conflictDup 0 4 5 8)
theorem t190251_ok : checkTreeNode 12 85 14 [1,3,11,10,9,13,5,7,0,2,6] [] [] t190251 = true := by
  decide +kernel
def t190250 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190250_ok : checkTreeNode 12 85 14 [1,3,11,10,9,0,5,7,0,2,6] [13] [] t190250 = true := by
  decide +kernel
def t190249 : CertTree := (.conflictDup 4 6 8 11)
theorem t190249_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,5,7,13,2,6] [] [] t190249 = true := by
  decide +kernel
def t190248 : CertTree := (.conflictDup 2 4 5 8)
theorem t190248_ok : checkTreeNode 12 85 14 [1,3,13,9,11,10,5,7,0,2,6] [] [] t190248 = true := by
  decide +kernel
def t190247 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190247_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,5,7,0,2,6] [13] [] t190247 = true := by
  decide +kernel
def t190246 : CertTree := (.conflictDup 4 6 8 11)
theorem t190246_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,5,7,13,2,6] [] [] t190246 = true := by
  decide +kernel
def t190245 : CertTree := (.conflictDup 1 3 5 7)
theorem t190245_ok : checkTreeNode 12 85 14 [1,3,13,9,10,11,5,7,0,2,6] [] [] t190245 = true := by
  decide +kernel
def t190244 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190244_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,5,7,0,2,6] [13] [] t190244 = true := by
  decide +kernel
def t190243 : CertTree := (.conflictDup 0 3 8 10)
theorem t190243_ok : checkTreeNode 12 85 14 [1,3,11,9,10,0,5,7,13,2,6] [] [] t190243 = true := by
  decide +kernel
def t190242 : CertTree := (.conflictDup 1 4 4 6)
theorem t190242_ok : checkTreeNode 12 85 14 [1,3,11,9,10,13,5,7,0,2,6] [] [] t190242 = true := by
  decide +kernel
def t190241 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190241_ok : checkTreeNode 12 85 14 [1,3,11,9,10,0,5,7,0,2,6] [13] [] t190241 = true := by
  decide +kernel
def t190240 : CertTree := (.conflictDup 4 7 8 11)
theorem t190240_ok : checkTreeNode 12 85 14 [1,3,0,11,9,7,5,10,13,2,6] [] [] t190240 = true := by
  decide +kernel
def t190239 : CertTree := (.conflictDup 1 3 4 6)
theorem t190239_ok : checkTreeNode 12 85 14 [1,3,13,11,9,7,5,10,0,2,6] [] [] t190239 = true := by
  decide +kernel
def t190238 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190238_ok : checkTreeNode 12 85 14 [1,3,0,11,9,7,5,10,0,2,6] [13] [] t190238 = true := by
  decide +kernel
def t190237 : CertTree := (.conflictDup 6 8 8 10)
theorem t190237_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,10,13,2,6] [] [] t190237 = true := by
  decide +kernel
def t190236 : CertTree := (.conflictDup 2 4 5 8)
theorem t190236_ok : checkTreeNode 12 85 14 [1,3,13,9,11,7,5,10,0,2,6] [] [] t190236 = true := by
  decide +kernel
def t190235 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190235_ok : checkTreeNode 12 85 14 [1,3,0,9,11,7,5,10,0,2,6] [13] [] t190235 = true := by
  decide +kernel
def t190234 : CertTree := (.conflictDup 3 6 7 10)
theorem t190234_ok : checkTreeNode 12 85 14 [1,3,0,9,10,7,5,11,13,2,6] [] [] t190234 = true := by
  decide +kernel
def t190233 : CertTree := (.conflictDup 1 3 6 8)
theorem t190233_ok : checkTreeNode 12 85 14 [1,3,13,9,10,7,5,11,0,2,6] [] [] t190233 = true := by
  decide +kernel
def t190232 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190232_ok : checkTreeNode 12 85 14 [1,3,0,9,10,7,5,11,0,2,6] [13] [] t190232 = true := by
  decide +kernel
def t190231 : CertTree := (.branch false t203142 [(5,t203143),(8,t203144)])
theorem t190231_ok : checkTreeNode 12 85 14 [1,3,9,11,7,0,5,10,0,2,6] [] [] t190231 = true := by
  dsimp only [t190231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203142_ok,t203143_ok,t203144_ok]
  decide +kernel
def t190230 : CertTree := (.conflictDup 4 6 7 9)
theorem t190230_ok : checkTreeNode 12 85 14 [1,3,0,7,12,10,5,13,9,2,6] [] [] t190230 = true := by
  decide +kernel
def t190229 : CertTree := (.conflictDup 0 3 8 11)
theorem t190229_ok : checkTreeNode 12 85 14 [1,3,13,7,12,10,5,0,9,2,6] [] [] t190229 = true := by
  decide +kernel
def t190228 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190228_ok : checkTreeNode 12 85 14 [1,3,0,7,12,10,5,0,9,2,6] [13] [] t190228 = true := by
  decide +kernel
def t164476 : CertTree := (.branch false t190256 [(2,t190257),(8,t190258)])
theorem t164476_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,5,7,0,2,6] [] [] t164476 = true := by
  dsimp only [t164476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190256_ok,t190257_ok,t190258_ok]
  decide +kernel
def t164475 : CertTree := (.branch false t190253 [(2,t190254),(8,t190255)])
theorem t164475_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,5,7,0,2,6] [] [] t164475 = true := by
  dsimp only [t164475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190253_ok,t190254_ok,t190255_ok]
  decide +kernel
def t164474 : CertTree := (.branch false t190250 [(5,t190251),(8,t190252)])
theorem t164474_ok : checkTreeNode 12 85 13 [1,3,11,10,9,0,5,7,0,2,6] [] [] t164474 = true := by
  dsimp only [t164474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190250_ok,t190251_ok,t190252_ok]
  decide +kernel
def t164473 : CertTree := (.branch false t190247 [(2,t190248),(8,t190249)])
theorem t164473_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,5,7,0,2,6] [] [] t164473 = true := by
  dsimp only [t164473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190247_ok,t190248_ok,t190249_ok]
  decide +kernel
def t164472 : CertTree := (.branch false t190244 [(2,t190245),(8,t190246)])
theorem t164472_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,5,7,0,2,6] [] [] t164472 = true := by
  dsimp only [t164472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190244_ok,t190245_ok,t190246_ok]
  decide +kernel
def t164471 : CertTree := (.branch false t190241 [(5,t190242),(8,t190243)])
theorem t164471_ok : checkTreeNode 12 85 13 [1,3,11,9,10,0,5,7,0,2,6] [] [] t164471 = true := by
  dsimp only [t164471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190241_ok,t190242_ok,t190243_ok]
  decide +kernel
def t164470 : CertTree := (.branch false t190238 [(2,t190239),(8,t190240)])
theorem t164470_ok : checkTreeNode 12 85 13 [1,3,0,11,9,7,5,10,0,2,6] [] [] t164470 = true := by
  dsimp only [t164470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190238_ok,t190239_ok,t190240_ok]
  decide +kernel
def t164469 : CertTree := (.branch false t190235 [(2,t190236),(8,t190237)])
theorem t164469_ok : checkTreeNode 12 85 13 [1,3,0,9,11,7,5,10,0,2,6] [] [] t164469 = true := by
  dsimp only [t164469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190235_ok,t190236_ok,t190237_ok]
  decide +kernel
def t164468 : CertTree := (.branch false t190232 [(2,t190233),(8,t190234)])
theorem t164468_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,5,11,0,2,6] [] [] t164468 = true := by
  dsimp only [t164468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190232_ok,t190233_ok,t190234_ok]
  decide +kernel
def t164467 : CertTree := (.conflictDup 6 8 8 10)
theorem t164467_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,5,9,12,2,6] [] [] t164467 = true := by
  decide +kernel
def t164466 : CertTree := (.conflictDup 1 3 5 7)
theorem t164466_ok : checkTreeNode 12 85 13 [1,3,12,11,7,10,5,9,0,2,6] [] [] t164466 = true := by
  decide +kernel
def t164465 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164465_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,5,9,0,2,6] [12] [] t164465 = true := by
  decide +kernel
def t164464 : CertTree := (.conflictDup 6 8 8 10)
theorem t164464_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,5,9,12,2,6] [] [] t164464 = true := by
  decide +kernel
def t164463 : CertTree := (.conflictDup 1 4 5 8)
theorem t164463_ok : checkTreeNode 12 85 13 [1,3,12,10,7,11,5,9,0,2,6] [] [] t164463 = true := by
  decide +kernel
def t164462 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164462_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,5,9,0,2,6] [12] [] t164462 = true := by
  decide +kernel
def t164461 : CertTree := (.conflictDup 5 7 8 10)
theorem t164461_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,5,10,12,2,6] [] [] t164461 = true := by
  decide +kernel
def t164460 : CertTree := (.conflictDup 1 3 6 8)
theorem t164460_ok : checkTreeNode 12 85 13 [1,3,12,11,7,9,5,10,0,2,6] [] [] t164460 = true := by
  decide +kernel
def t164459 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164459_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,5,10,0,2,6] [12] [] t164459 = true := by
  decide +kernel
def t164458 : CertTree := (.conflictDup 3 7 7 11)
theorem t164458_ok : checkTreeNode 12 85 13 [1,3,0,10,7,9,5,12,11,2,6] [] [] t164458 = true := by
  decide +kernel
def t164457 : CertTree := (.conflictDup 0 3 4 6)
theorem t164457_ok : checkTreeNode 12 85 13 [1,3,12,10,7,9,5,0,11,2,6] [] [] t164457 = true := by
  decide +kernel
def t164456 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164456_ok : checkTreeNode 12 85 13 [1,3,0,10,7,9,5,0,11,2,6] [12] [] t164456 = true := by
  decide +kernel
def t164455 : CertTree := (.conflictDup 4 6 8 11)
theorem t164455_ok : checkTreeNode 12 85 13 [1,3,0,9,7,12,5,10,11,2,6] [] [] t164455 = true := by
  decide +kernel
def t164454 : CertTree := (.conflictDup 2 4 7 9)
theorem t164454_ok : checkTreeNode 12 85 13 [1,3,12,9,7,0,5,10,11,2,6] [] [] t164454 = true := by
  decide +kernel
def t164453 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164453_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,5,10,11,2,6] [12] [] t164453 = true := by
  decide +kernel
def t164452 : CertTree := (.conflictDup 3 7 7 11)
theorem t164452_ok : checkTreeNode 12 85 13 [1,3,0,9,7,10,5,12,11,2,6] [] [] t164452 = true := by
  decide +kernel
def t164451 : CertTree := (.conflictDup 1 3 5 7)
theorem t164451_ok : checkTreeNode 12 85 13 [1,3,12,9,7,10,5,0,11,2,6] [] [] t164451 = true := by
  decide +kernel
def t164450 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164450_ok : checkTreeNode 12 85 13 [1,3,0,9,7,10,5,0,11,2,6] [12] [] t164450 = true := by
  decide +kernel
def t164449 : CertTree := (.advance 0 3 t190231)
theorem t164449_ok : checkTreeNode 12 85 13 [1,3,9,11,7,0,5,10,0,2,6] [] [] t164449 = true := by
  dsimp only [t164449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190231_ok]
  decide +kernel
def t164448 : CertTree := (.conflictDup 6 8 8 11)
theorem t164448_ok : checkTreeNode 12 85 13 [1,3,0,7,0,10,5,12,9,2,6] [] [] t164448 = true := by
  decide +kernel
def t164447 : CertTree := (.branch false t190228 [(2,t190229),(7,t190230)])
theorem t164447_ok : checkTreeNode 12 85 13 [1,3,0,7,12,10,5,0,9,2,6] [] [] t164447 = true := by
  dsimp only [t164447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190228_ok,t190229_ok,t190230_ok]
  decide +kernel
def t164446 : CertTree := (.conflictDup 1 3 5 7)
theorem t164446_ok : checkTreeNode 12 85 13 [1,3,12,7,0,10,5,0,9,2,6] [] [] t164446 = true := by
  decide +kernel
def t164445 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164445_ok : checkTreeNode 12 85 13 [1,3,0,7,0,10,5,0,9,2,6] [12] [] t164445 = true := by
  decide +kernel
def t164444 : CertTree := (.conflictDup 6 8 8 10)
theorem t164444_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,5,9,12,2,6] [] [] t164444 = true := by
  decide +kernel
def t164443 : CertTree := (.conflictDup 1 3 5 7)
theorem t164443_ok : checkTreeNode 12 85 13 [1,3,12,7,11,10,5,9,0,2,6] [] [] t164443 = true := by
  decide +kernel
def t164442 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164442_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,5,9,0,2,6] [12] [] t164442 = true := by
  decide +kernel
def t164441 : CertTree := (.conflictDup 6 8 8 10)
theorem t164441_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,5,9,12,2,6] [] [] t164441 = true := by
  decide +kernel
def t164440 : CertTree := (.conflictDup 0 3 5 7)
theorem t164440_ok : checkTreeNode 12 85 13 [1,3,12,7,10,11,5,9,0,2,6] [] [] t164440 = true := by
  decide +kernel
def t164439 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164439_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,5,9,0,2,6] [12] [] t164439 = true := by
  decide +kernel
def t164438 : CertTree := (.conflictDup 4 6 8 11)
theorem t164438_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,5,10,12,2,6] [] [] t164438 = true := by
  decide +kernel
def t164437 : CertTree := (.conflictDup 1 3 6 8)
theorem t164437_ok : checkTreeNode 12 85 13 [1,3,12,7,11,9,5,10,0,2,6] [] [] t164437 = true := by
  decide +kernel
def t164436 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164436_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,5,10,0,2,6] [12] [] t164436 = true := by
  decide +kernel
def t164435 : CertTree := (.conflictDup 5 7 8 10)
theorem t164435_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,5,11,12,2,6] [] [] t164435 = true := by
  decide +kernel
def t164434 : CertTree := (.conflictDup 0 3 6 8)
theorem t164434_ok : checkTreeNode 12 85 13 [1,3,12,7,10,9,5,11,0,2,6] [] [] t164434 = true := by
  decide +kernel
def t164433 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164433_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,5,11,0,2,6] [12] [] t164433 = true := by
  decide +kernel
def t164432 : CertTree := (.conflictDup 4 6 7 9)
theorem t164432_ok : checkTreeNode 12 85 13 [1,3,0,7,9,12,5,10,11,2,6] [] [] t164432 = true := by
  decide +kernel
def t164431 : CertTree := (.conflictDup 2 4 8 11)
theorem t164431_ok : checkTreeNode 12 85 13 [1,3,12,7,9,0,5,10,11,2,6] [] [] t164431 = true := by
  decide +kernel
def t164430 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164430_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,5,10,11,2,6] [12] [] t164430 = true := by
  decide +kernel
def t127406 : CertTree := (.conflictDup 4 6 8 11)
theorem t127406_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,5,7,11,2,6] [] [] t127406 = true := by
  decide +kernel
def t127405 : CertTree := (.conflictDup 3 5 5 8)
theorem t127405_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,5,7,0,2,6] [] [] t127405 = true := by
  decide +kernel
def t127404 : CertTree := (.conflictDup 1 3 5 7)
theorem t127404_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,5,7,0,2,6] [] [] t127404 = true := by
  decide +kernel
def t127403 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127403_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,5,7,0,2,6] [11] [] t127403 = true := by
  decide +kernel
def t127402 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127402_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,5,7,11,2,6] [] [] t127402 = true := by
  decide +kernel
def t127401 : CertTree := (.conflictDup 3 5 5 8)
theorem t127401_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,5,7,0,2,6] [] [] t127401 = true := by
  decide +kernel
def t127400 : CertTree := (.conflictDup 2 4 5 8)
theorem t127400_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,5,7,0,2,6] [] [] t127400 = true := by
  decide +kernel
def t127399 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127399_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,5,7,0,2,6] [11] [] t127399 = true := by
  decide +kernel
def t127398 : CertTree := (.conflictDup 4 6 8 11)
theorem t127398_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,5,7,11,2,6] [] [] t127398 = true := by
  decide +kernel
def t127397 : CertTree := (.advance 6 8 t164476)
theorem t127397_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,5,7,0,2,6] [] [] t127397 = true := by
  dsimp only [t127397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164476_ok]
  decide +kernel
def t127396 : CertTree := (.conflictDup 0 3 5 7)
theorem t127396_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,5,7,0,2,6] [] [] t127396 = true := by
  decide +kernel
def t127395 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127395_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,5,7,0,2,6] [11] [] t127395 = true := by
  decide +kernel
def t127394 : CertTree := (.conflictDup 3 5 8 11)
theorem t127394_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,5,7,11,2,6] [] [] t127394 = true := by
  decide +kernel
def t127393 : CertTree := (.advance 6 8 t164475)
theorem t127393_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,5,7,0,2,6] [] [] t127393 = true := by
  dsimp only [t127393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164475_ok]
  decide +kernel
def t127392 : CertTree := (.advance 6 8 t164474)
theorem t127392_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,5,7,0,2,6] [] [] t127392 = true := by
  dsimp only [t127392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164474_ok]
  decide +kernel
def t127391 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127391_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,5,7,0,2,6] [11] [] t127391 = true := by
  decide +kernel
def t127390 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127390_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,5,7,11,2,6] [] [] t127390 = true := by
  decide +kernel
def t127389 : CertTree := (.advance 6 8 t164473)
theorem t127389_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,5,7,0,2,6] [] [] t127389 = true := by
  dsimp only [t127389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164473_ok]
  decide +kernel
def t127388 : CertTree := (.conflictDup 0 3 5 7)
theorem t127388_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,5,7,0,2,6] [] [] t127388 = true := by
  decide +kernel
def t127387 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127387_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,5,7,0,2,6] [11] [] t127387 = true := by
  decide +kernel
def t127386 : CertTree := (.conflictDup 3 5 8 11)
theorem t127386_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,5,7,11,2,6] [] [] t127386 = true := by
  decide +kernel
def t127385 : CertTree := (.advance 6 8 t164472)
theorem t127385_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,5,7,0,2,6] [] [] t127385 = true := by
  dsimp only [t127385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164472_ok]
  decide +kernel
def t127384 : CertTree := (.advance 6 8 t164471)
theorem t127384_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,5,7,0,2,6] [] [] t127384 = true := by
  dsimp only [t127384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164471_ok]
  decide +kernel
def t127383 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127383_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,5,7,0,2,6] [11] [] t127383 = true := by
  decide +kernel
def t127382 : CertTree := (.conflictDup 4 7 7 10)
theorem t127382_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,5,9,11,2,6] [] [] t127382 = true := by
  decide +kernel
def t127381 : CertTree := (.conflictDup 3 5 5 8)
theorem t127381_ok : checkTreeNode 12 85 12 [1,3,0,11,10,7,5,9,0,2,6] [] [] t127381 = true := by
  decide +kernel
def t127380 : CertTree := (.conflictDup 1 3 6 8)
theorem t127380_ok : checkTreeNode 12 85 12 [1,3,11,0,10,7,5,9,0,2,6] [] [] t127380 = true := by
  decide +kernel
def t127379 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127379_ok : checkTreeNode 12 85 12 [1,3,0,0,10,7,5,9,0,2,6] [11] [] t127379 = true := by
  decide +kernel
def t127378 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127378_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,5,9,11,2,6] [] [] t127378 = true := by
  decide +kernel
def t127377 : CertTree := (.conflictDup 3 5 5 8)
theorem t127377_ok : checkTreeNode 12 85 12 [1,3,0,10,11,7,5,9,0,2,6] [] [] t127377 = true := by
  decide +kernel
def t127376 : CertTree := (.conflictDup 1 3 6 8)
theorem t127376_ok : checkTreeNode 12 85 12 [1,3,11,10,0,7,5,9,0,2,6] [] [] t127376 = true := by
  decide +kernel
def t127375 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127375_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,5,9,0,2,6] [11] [] t127375 = true := by
  decide +kernel
def t127374 : CertTree := (.conflictDup 4 7 7 9)
theorem t127374_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,5,10,11,2,6] [] [] t127374 = true := by
  decide +kernel
def t127373 : CertTree := (.advance 5 7 t164470)
theorem t127373_ok : checkTreeNode 12 85 12 [1,3,0,11,9,7,5,10,0,2,6] [] [] t127373 = true := by
  dsimp only [t127373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164470_ok]
  decide +kernel
def t127372 : CertTree := (.conflictDup 0 3 6 8)
theorem t127372_ok : checkTreeNode 12 85 12 [1,3,11,0,9,7,5,10,0,2,6] [] [] t127372 = true := by
  decide +kernel
def t127371 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127371_ok : checkTreeNode 12 85 12 [1,3,0,0,9,7,5,10,0,2,6] [11] [] t127371 = true := by
  decide +kernel
def t127370 : CertTree := (.conflictDup 3 5 8 11)
theorem t127370_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,5,0,11,2,6] [] [] t127370 = true := by
  decide +kernel
def t127369 : CertTree := (.conflictDup 4 6 6 8)
theorem t127369_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,5,11,0,2,6] [] [] t127369 = true := by
  decide +kernel
def t127368 : CertTree := (.conflictDup 2 4 4 7)
theorem t127368_ok : checkTreeNode 12 85 12 [1,3,11,10,9,7,5,0,0,2,6] [] [] t127368 = true := by
  decide +kernel
def t127367 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127367_ok : checkTreeNode 12 85 12 [1,3,0,10,9,7,5,0,0,2,6] [11] [] t127367 = true := by
  decide +kernel
def t127366 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t127366_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,10,11,2,6] [] [] t127366 = true := by
  decide +kernel
def t127365 : CertTree := (.advance 5 7 t164469)
theorem t127365_ok : checkTreeNode 12 85 12 [1,3,0,9,11,7,5,10,0,2,6] [] [] t127365 = true := by
  dsimp only [t127365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164469_ok]
  decide +kernel
def t127364 : CertTree := (.conflictDup 0 3 6 8)
theorem t127364_ok : checkTreeNode 12 85 12 [1,3,11,9,0,7,5,10,0,2,6] [] [] t127364 = true := by
  decide +kernel
def t127363 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127363_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,5,10,0,2,6] [11] [] t127363 = true := by
  decide +kernel
def t127362 : CertTree := (.conflictDup 3 5 8 11)
theorem t127362_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,5,0,11,2,6] [] [] t127362 = true := by
  decide +kernel
def t127361 : CertTree := (.advance 5 7 t164468)
theorem t127361_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,5,11,0,2,6] [] [] t127361 = true := by
  dsimp only [t127361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164468_ok]
  decide +kernel
def t127360 : CertTree := (.dual 10001 [(1429,p 0x1744841c420c),(2857,p 0xaa2420e)] [])
theorem t127360_ok : checkTreeNode 12 85 12 [1,3,11,9,10,7,5,0,0,2,6] [] [] t127360 = true := by
  decide +kernel
def t127359 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127359_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,5,0,0,2,6] [11] [] t127359 = true := by
  decide +kernel
def t127358 : CertTree := (.conflictDup 4 7 7 10)
theorem t127358_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,5,9,11,2,6] [] [] t127358 = true := by
  decide +kernel
def t127357 : CertTree := (.branch false t164465 [(2,t164466),(8,t164467)])
theorem t127357_ok : checkTreeNode 12 85 12 [1,3,0,11,7,10,5,9,0,2,6] [] [] t127357 = true := by
  dsimp only [t127357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164465_ok,t164466_ok,t164467_ok]
  decide +kernel
def t127356 : CertTree := (.conflictDup 1 3 6 8)
theorem t127356_ok : checkTreeNode 12 85 12 [1,3,11,0,7,10,5,9,0,2,6] [] [] t127356 = true := by
  decide +kernel
def t127355 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127355_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,5,9,0,2,6] [11] [] t127355 = true := by
  decide +kernel
def t127354 : CertTree := (.dual 10000 [(556,p 0x54831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t127354_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,5,9,11,2,6] [] [] t127354 = true := by
  decide +kernel
def t127353 : CertTree := (.branch false t164462 [(2,t164463),(8,t164464)])
theorem t127353_ok : checkTreeNode 12 85 12 [1,3,0,10,7,11,5,9,0,2,6] [] [] t127353 = true := by
  dsimp only [t127353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164462_ok,t164463_ok,t164464_ok]
  decide +kernel
def t127352 : CertTree := (.conflictDup 1 3 6 8)
theorem t127352_ok : checkTreeNode 12 85 12 [1,3,11,10,7,0,5,9,0,2,6] [] [] t127352 = true := by
  decide +kernel
def t127351 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127351_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,5,9,0,2,6] [11] [] t127351 = true := by
  decide +kernel
def t127350 : CertTree := (.conflictDup 4 7 7 9)
theorem t127350_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,5,11,10,2,6] [] [] t127350 = true := by
  decide +kernel
def t127349 : CertTree := (.conflictDup 3 5 8 11)
theorem t127349_ok : checkTreeNode 12 85 12 [1,3,0,11,7,9,5,0,10,2,6] [] [] t127349 = true := by
  decide +kernel
def t127348 : CertTree := (.conflictDup 1 3 5 7)
theorem t127348_ok : checkTreeNode 12 85 12 [1,3,11,0,7,9,5,0,10,2,6] [] [] t127348 = true := by
  decide +kernel
def t127347 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t127347_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,5,0,10,2,6] [11] [] t127347 = true := by
  decide +kernel
def t127346 : CertTree := (.conflictDup 4 7 7 9)
theorem t127346_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,5,10,11,2,6] [] [] t127346 = true := by
  decide +kernel
def t127345 : CertTree := (.branch false t164459 [(2,t164460),(8,t164461)])
theorem t127345_ok : checkTreeNode 12 85 12 [1,3,0,11,7,9,5,10,0,2,6] [] [] t127345 = true := by
  dsimp only [t127345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164459_ok,t164460_ok,t164461_ok]
  decide +kernel
def t127344 : CertTree := (.conflictDup 0 3 6 8)
theorem t127344_ok : checkTreeNode 12 85 12 [1,3,11,0,7,9,5,10,0,2,6] [] [] t127344 = true := by
  decide +kernel
def t127343 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127343_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,5,10,0,2,6] [11] [] t127343 = true := by
  decide +kernel
def t127342 : CertTree := (.branch false t164456 [(2,t164457),(7,t164458)])
theorem t127342_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,5,0,11,2,6] [] [] t127342 = true := by
  dsimp only [t127342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164456_ok,t164457_ok,t164458_ok]
  decide +kernel
def t127341 : CertTree := (.conflictDup 4 6 6 8)
theorem t127341_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,5,11,0,2,6] [] [] t127341 = true := by
  decide +kernel
def t127340 : CertTree := (.conflictDup 1 3 5 7)
theorem t127340_ok : checkTreeNode 12 85 12 [1,3,11,10,7,9,5,0,0,2,6] [] [] t127340 = true := by
  decide +kernel
def t127339 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127339_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,5,0,0,2,6] [11] [] t127339 = true := by
  decide +kernel
def t127338 : CertTree := (.conflictDup 3 5 6 8)
theorem t127338_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,5,11,10,2,6] [] [] t127338 = true := by
  decide +kernel
def t127337 : CertTree := (.conflictDup 4 6 8 11)
theorem t127337_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,5,0,10,2,6] [] [] t127337 = true := by
  decide +kernel
def t127336 : CertTree := (.dual 10 [(1,p 0x2e520e4473143988),(1,p 0x1121071e318a)] [])
theorem t127336_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,5,0,10,2,6] [] [] t127336 = true := by
  decide +kernel
def t127335 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t127335_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,5,0,10,2,6] [11] [] t127335 = true := by
  decide +kernel
def t127334 : CertTree := (.branch false t164453 [(2,t164454),(5,t164455)])
theorem t127334_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,5,10,11,2,6] [] [] t127334 = true := by
  dsimp only [t127334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164453_ok,t164454_ok,t164455_ok]
  decide +kernel
def t127333 : CertTree := (.conflictDup 3 5 5 7)
theorem t127333_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,5,10,0,2,6] [] [] t127333 = true := by
  decide +kernel
def t127332 : CertTree := (.conflictDup 0 3 6 8)
theorem t127332_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,5,10,0,2,6] [] [] t127332 = true := by
  decide +kernel
def t127331 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127331_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,5,10,0,2,6] [11] [] t127331 = true := by
  decide +kernel
def t127330 : CertTree := (.branch false t164450 [(2,t164451),(7,t164452)])
theorem t127330_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,5,0,11,2,6] [] [] t127330 = true := by
  dsimp only [t127330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164450_ok,t164451_ok,t164452_ok]
  decide +kernel
def t127329 : CertTree := (.conflictDup 3 5 6 8)
theorem t127329_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,5,11,0,2,6] [] [] t127329 = true := by
  decide +kernel
def t127328 : CertTree := (.conflictDup 0 3 5 7)
theorem t127328_ok : checkTreeNode 12 85 12 [1,3,11,9,7,10,5,0,0,2,6] [] [] t127328 = true := by
  decide +kernel
def t127327 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127327_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,5,0,0,2,6] [11] [] t127327 = true := by
  decide +kernel
def t127326 : CertTree := (.conflictDup 0 3 8 10)
theorem t127326_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,10,11,2,6] [] [] t127326 = true := by
  decide +kernel
def t127325 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t127325_ok : checkTreeNode 12 85 12 [1,3,9,0,7,11,5,10,0,2,6] [] [] t127325 = true := by
  decide +kernel
def t127324 : CertTree := (.advance 1 3 t164449)
theorem t127324_ok : checkTreeNode 12 85 12 [1,3,9,11,7,0,5,10,0,2,6] [] [] t127324 = true := by
  dsimp only [t127324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164449_ok]
  decide +kernel
def t127323 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t127323_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,10,0,2,6] [11] [] t127323 = true := by
  decide +kernel
def t127322 : CertTree := (.branch false t164445 [(2,t164446),(4,t164447),(7,t164448)])
theorem t127322_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,5,0,9,2,6] [] [] t127322 = true := by
  dsimp only [t127322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164445_ok,t164446_ok,t164447_ok,t164448_ok]
  decide +kernel
def t127321 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t127321_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,5,9,11,2,6] [] [] t127321 = true := by
  decide +kernel
def t127320 : CertTree := (.branch false t164442 [(2,t164443),(8,t164444)])
theorem t127320_ok : checkTreeNode 12 85 12 [1,3,0,7,11,10,5,9,0,2,6] [] [] t127320 = true := by
  dsimp only [t127320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164442_ok,t164443_ok,t164444_ok]
  decide +kernel
def t127319 : CertTree := (.conflictDup 1 3 6 8)
theorem t127319_ok : checkTreeNode 12 85 12 [1,3,11,7,0,10,5,9,0,2,6] [] [] t127319 = true := by
  decide +kernel
def t127318 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127318_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,5,9,0,2,6] [11] [] t127318 = true := by
  decide +kernel
def t127317 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t127317_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,5,9,11,2,6] [] [] t127317 = true := by
  decide +kernel
def t127316 : CertTree := (.branch false t164439 [(2,t164440),(8,t164441)])
theorem t127316_ok : checkTreeNode 12 85 12 [1,3,0,7,10,11,5,9,0,2,6] [] [] t127316 = true := by
  dsimp only [t127316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164439_ok,t164440_ok,t164441_ok]
  decide +kernel
def t127315 : CertTree := (.conflictDup 1 3 6 8)
theorem t127315_ok : checkTreeNode 12 85 12 [1,3,11,7,10,0,5,9,0,2,6] [] [] t127315 = true := by
  decide +kernel
def t127314 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127314_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,5,9,0,2,6] [11] [] t127314 = true := by
  decide +kernel
def t127313 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t127313_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,11,10,2,6] [] [] t127313 = true := by
  decide +kernel
def t127312 : CertTree := (.conflictDup 3 5 8 11)
theorem t127312_ok : checkTreeNode 12 85 12 [1,3,0,7,11,9,5,0,10,2,6] [] [] t127312 = true := by
  decide +kernel
def t127311 : CertTree := (.conflictDup 2 4 8 11)
theorem t127311_ok : checkTreeNode 12 85 12 [1,3,11,7,0,9,5,0,10,2,6] [] [] t127311 = true := by
  decide +kernel
def t127310 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t127310_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,0,10,2,6] [11] [] t127310 = true := by
  decide +kernel
def t127309 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t127309_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,10,11,2,6] [] [] t127309 = true := by
  decide +kernel
def t127308 : CertTree := (.branch false t164436 [(2,t164437),(8,t164438)])
theorem t127308_ok : checkTreeNode 12 85 12 [1,3,0,7,11,9,5,10,0,2,6] [] [] t127308 = true := by
  dsimp only [t127308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164436_ok,t164437_ok,t164438_ok]
  decide +kernel
def t127307 : CertTree := (.conflictDup 0 3 6 8)
theorem t127307_ok : checkTreeNode 12 85 12 [1,3,11,7,0,9,5,10,0,2,6] [] [] t127307 = true := by
  decide +kernel
def t127306 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127306_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,10,0,2,6] [11] [] t127306 = true := by
  decide +kernel
def t127305 : CertTree := (.conflictDup 4 6 8 11)
theorem t127305_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,5,0,11,2,6] [] [] t127305 = true := by
  decide +kernel
def t127304 : CertTree := (.branch false t164433 [(2,t164434),(8,t164435)])
theorem t127304_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,5,11,0,2,6] [] [] t127304 = true := by
  dsimp only [t127304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164433_ok,t164434_ok,t164435_ok]
  decide +kernel
def t127303 : CertTree := (.conflictDup 1 3 5 7)
theorem t127303_ok : checkTreeNode 12 85 12 [1,3,11,7,10,9,5,0,0,2,6] [] [] t127303 = true := by
  decide +kernel
def t127302 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127302_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,5,0,0,2,6] [11] [] t127302 = true := by
  decide +kernel
def t127301 : CertTree := (.conflictDup 3 5 6 8)
theorem t127301_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,5,11,10,2,6] [] [] t127301 = true := by
  decide +kernel
def t127300 : CertTree := (.conflictDup 3 5 5 7)
theorem t127300_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,5,0,10,2,6] [] [] t127300 = true := by
  decide +kernel
def t127299 : CertTree := (.conflictDup 2 4 8 11)
theorem t127299_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,5,0,10,2,6] [] [] t127299 = true := by
  decide +kernel
def t127298 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t127298_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,5,0,10,2,6] [11] [] t127298 = true := by
  decide +kernel
def t127297 : CertTree := (.branch false t164430 [(2,t164431),(5,t164432)])
theorem t127297_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,5,10,11,2,6] [] [] t127297 = true := by
  dsimp only [t127297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164430_ok,t164431_ok,t164432_ok]
  decide +kernel
def t127296 : CertTree := (.conflictDup 3 5 5 7)
theorem t127296_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,5,10,0,2,6] [] [] t127296 = true := by
  decide +kernel
def t127295 : CertTree := (.conflictDup 0 3 6 8)
theorem t127295_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,5,10,0,2,6] [] [] t127295 = true := by
  decide +kernel
def t127294 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127294_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,5,10,0,2,6] [11] [] t127294 = true := by
  decide +kernel
def t127293 : CertTree := (.conflictDup 4 6 8 11)
theorem t127293_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,5,0,11,2,6] [] [] t127293 = true := by
  decide +kernel
def t127292 : CertTree := (.conflictDup 3 5 6 8)
theorem t127292_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,5,11,0,2,6] [] [] t127292 = true := by
  decide +kernel
def t127291 : CertTree := (.conflictDup 0 3 5 7)
theorem t127291_ok : checkTreeNode 12 85 12 [1,3,11,7,9,10,5,0,0,2,6] [] [] t127291 = true := by
  decide +kernel
def t127290 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127290_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,5,0,0,2,6] [11] [] t127290 = true := by
  decide +kernel
def t90380 : CertTree := (.conflictDup 6 8 8 10)
theorem t90380_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,5,7,10,2,6] [] [] t90380 = true := by
  decide +kernel
def t90379 : CertTree := (.branch false t127403 [(2,t127404),(3,t127405),(8,t127406)])
theorem t90379_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,5,7,0,2,6] [] [] t90379 = true := by
  dsimp only [t90379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127403_ok,t127404_ok,t127405_ok,t127406_ok]
  decide +kernel
def t90378 : CertTree := (.branch false t127399 [(2,t127400),(4,t127401),(8,t127402)])
theorem t90378_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,5,7,0,2,6] [] [] t90378 = true := by
  dsimp only [t90378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127399_ok,t127400_ok,t127401_ok,t127402_ok]
  decide +kernel
def t90377 : CertTree := (.conflictDup 0 3 5 7)
theorem t90377_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,5,7,0,2,6] [] [] t90377 = true := by
  decide +kernel
def t90376 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90376_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,5,7,0,2,6] [10] [] t90376 = true := by
  decide +kernel
def t90375 : CertTree := (.conflictDup 6 8 8 10)
theorem t90375_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,5,7,10,2,6] [] [] t90375 = true := by
  decide +kernel
def t90374 : CertTree := (.branch false t127395 [(2,t127396),(3,t127397),(8,t127398)])
theorem t90374_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,5,7,0,2,6] [] [] t90374 = true := by
  dsimp only [t90374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127395_ok,t127396_ok,t127397_ok,t127398_ok]
  decide +kernel
def t90373 : CertTree := (.branch false t127391 [(2,t127392),(5,t127393),(8,t127394)])
theorem t90373_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,5,7,0,2,6] [] [] t90373 = true := by
  dsimp only [t90373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127391_ok,t127392_ok,t127393_ok,t127394_ok]
  decide +kernel
def t90372 : CertTree := (.dual 2 [(1,p 0x1494863182108),(1,p 0x63182108)] [])
theorem t90372_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,5,7,0,2,6] [] [] t90372 = true := by
  decide +kernel
def t90371 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90371_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,5,7,0,2,6] [10] [] t90371 = true := by
  decide +kernel
def t90370 : CertTree := (.conflictDup 6 8 8 10)
theorem t90370_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,5,7,10,2,6] [] [] t90370 = true := by
  decide +kernel
def t90369 : CertTree := (.branch false t127387 [(2,t127388),(4,t127389),(8,t127390)])
theorem t90369_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,5,7,0,2,6] [] [] t90369 = true := by
  dsimp only [t90369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127387_ok,t127388_ok,t127389_ok,t127390_ok]
  decide +kernel
def t90368 : CertTree := (.branch false t127383 [(2,t127384),(5,t127385),(8,t127386)])
theorem t90368_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,5,7,0,2,6] [] [] t90368 = true := by
  dsimp only [t90368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127383_ok,t127384_ok,t127385_ok,t127386_ok]
  decide +kernel
def t90367 : CertTree := (.dual 8 [(1,p 0x172d281493913452902946),(4,p 0x1a294a)] [])
theorem t90367_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,5,7,0,2,6] [] [] t90367 = true := by
  decide +kernel
def t90366 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90366_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,5,7,0,2,6] [10] [] t90366 = true := by
  decide +kernel
def t90365 : CertTree := (.conflictDup 5 7 8 10)
theorem t90365_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,5,9,10,2,6] [] [] t90365 = true := by
  decide +kernel
def t90364 : CertTree := (.branch false t127379 [(2,t127380),(3,t127381),(8,t127382)])
theorem t90364_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,5,9,0,2,6] [] [] t90364 = true := by
  dsimp only [t90364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127379_ok,t127380_ok,t127381_ok,t127382_ok]
  decide +kernel
def t90363 : CertTree := (.branch false t127375 [(2,t127376),(4,t127377),(8,t127378)])
theorem t90363_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,5,9,0,2,6] [] [] t90363 = true := by
  dsimp only [t90363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127375_ok,t127376_ok,t127377_ok,t127378_ok]
  decide +kernel
def t90362 : CertTree := (.conflictDup 0 3 6 8)
theorem t90362_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,5,9,0,2,6] [] [] t90362 = true := by
  decide +kernel
def t90361 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90361_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,5,9,0,2,6] [10] [] t90361 = true := by
  decide +kernel
def t90360 : CertTree := (.conflictDup 5 7 8 10)
theorem t90360_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,5,0,10,2,6] [] [] t90360 = true := by
  decide +kernel
def t90359 : CertTree := (.branch false t127371 [(2,t127372),(3,t127373),(8,t127374)])
theorem t90359_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,5,10,0,2,6] [] [] t90359 = true := by
  dsimp only [t90359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127371_ok,t127372_ok,t127373_ok,t127374_ok]
  decide +kernel
def t90358 : CertTree := (.branch false t127367 [(2,t127368),(7,t127369),(8,t127370)])
theorem t90358_ok : checkTreeNode 12 85 11 [1,3,0,10,9,7,5,0,0,2,6] [] [] t90358 = true := by
  dsimp only [t90358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127367_ok,t127368_ok,t127369_ok,t127370_ok]
  decide +kernel
def t90357 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t90357_ok : checkTreeNode 12 85 11 [1,3,10,0,9,7,5,0,0,2,6] [] [] t90357 = true := by
  decide +kernel
def t90356 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90356_ok : checkTreeNode 12 85 11 [1,3,0,0,9,7,5,0,0,2,6] [10] [] t90356 = true := by
  decide +kernel
def t90355 : CertTree := (.conflictDup 5 7 8 10)
theorem t90355_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,0,10,2,6] [] [] t90355 = true := by
  decide +kernel
def t90354 : CertTree := (.branch false t127363 [(2,t127364),(4,t127365),(8,t127366)])
theorem t90354_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,10,0,2,6] [] [] t90354 = true := by
  dsimp only [t90354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127363_ok,t127364_ok,t127365_ok,t127366_ok]
  decide +kernel
def t90353 : CertTree := (.branch false t127359 [(2,t127360),(7,t127361),(8,t127362)])
theorem t90353_ok : checkTreeNode 12 85 11 [1,3,0,9,10,7,5,0,0,2,6] [] [] t90353 = true := by
  dsimp only [t90353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127359_ok,t127360_ok,t127361_ok,t127362_ok]
  decide +kernel
def t90352 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t90352_ok : checkTreeNode 12 85 11 [1,3,10,9,0,7,5,0,0,2,6] [] [] t90352 = true := by
  decide +kernel
def t90351 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90351_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,5,0,0,2,6] [10] [] t90351 = true := by
  decide +kernel
def t90350 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t90350_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,10,9,2,6] [] [] t90350 = true := by
  decide +kernel
def t90349 : CertTree := (.conflictDup 4 6 8 11)
theorem t90349_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,5,0,9,2,6] [] [] t90349 = true := by
  decide +kernel
def t90348 : CertTree := (.conflictDup 3 5 8 11)
theorem t90348_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,5,0,9,2,6] [] [] t90348 = true := by
  decide +kernel
def t90347 : CertTree := (.dual 2 [(1,p 0x89083873182908)] [])
theorem t90347_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,5,0,9,2,6] [] [] t90347 = true := by
  decide +kernel
def t90346 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t90346_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,0,9,2,6] [10] [] t90346 = true := by
  decide +kernel
def t90345 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t90345_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,9,10,2,6] [] [] t90345 = true := by
  decide +kernel
def t90344 : CertTree := (.branch false t127355 [(2,t127356),(3,t127357),(8,t127358)])
theorem t90344_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,5,9,0,2,6] [] [] t90344 = true := by
  dsimp only [t90344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127355_ok,t127356_ok,t127357_ok,t127358_ok]
  decide +kernel
def t90343 : CertTree := (.branch false t127351 [(2,t127352),(5,t127353),(8,t127354)])
theorem t90343_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,5,9,0,2,6] [] [] t90343 = true := by
  dsimp only [t90343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127351_ok,t127352_ok,t127353_ok,t127354_ok]
  decide +kernel
def t90342 : CertTree := (.conflictDup 0 3 6 8)
theorem t90342_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,5,9,0,2,6] [] [] t90342 = true := by
  decide +kernel
def t90341 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90341_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,9,0,2,6] [10] [] t90341 = true := by
  decide +kernel
def t90340 : CertTree := (.branch false t127347 [(2,t127348),(3,t127349),(7,t127350)])
theorem t90340_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,5,0,10,2,6] [] [] t90340 = true := by
  dsimp only [t90340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127347_ok,t127348_ok,t127349_ok,t127350_ok]
  decide +kernel
def t90339 : CertTree := (.branch false t127343 [(2,t127344),(3,t127345),(8,t127346)])
theorem t90339_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,5,10,0,2,6] [] [] t90339 = true := by
  dsimp only [t90339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127343_ok,t127344_ok,t127345_ok,t127346_ok]
  decide +kernel
def t90338 : CertTree := (.branch false t127339 [(2,t127340),(7,t127341),(8,t127342)])
theorem t90338_ok : checkTreeNode 12 85 11 [1,3,0,10,7,9,5,0,0,2,6] [] [] t90338 = true := by
  dsimp only [t90338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127339_ok,t127340_ok,t127341_ok,t127342_ok]
  decide +kernel
def t90337 : CertTree := (.conflictDup 0 3 5 7)
theorem t90337_ok : checkTreeNode 12 85 11 [1,3,10,0,7,9,5,0,0,2,6] [] [] t90337 = true := by
  decide +kernel
def t90336 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90336_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,5,0,0,2,6] [10] [] t90336 = true := by
  decide +kernel
def t90335 : CertTree := (.branch false t127335 [(2,t127336),(5,t127337),(7,t127338)])
theorem t90335_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,5,0,10,2,6] [] [] t90335 = true := by
  dsimp only [t90335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127335_ok,t127336_ok,t127337_ok,t127338_ok]
  decide +kernel
def t90334 : CertTree := (.branch false t127331 [(2,t127332),(5,t127333),(8,t127334)])
theorem t90334_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,5,10,0,2,6] [] [] t90334 = true := by
  dsimp only [t90334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127331_ok,t127332_ok,t127333_ok,t127334_ok]
  decide +kernel
def t90333 : CertTree := (.branch false t127327 [(2,t127328),(7,t127329),(8,t127330)])
theorem t90333_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,5,0,0,2,6] [] [] t90333 = true := by
  dsimp only [t90333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127327_ok,t127328_ok,t127329_ok,t127330_ok]
  decide +kernel
def t90332 : CertTree := (.dual 6 [(1,p 0xbaa4a0e4473143188)] [])
theorem t90332_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,5,0,0,2,6] [] [] t90332 = true := by
  decide +kernel
def t90331 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90331_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,5,0,0,2,6] [10] [] t90331 = true := by
  decide +kernel
def t90330 : CertTree := (.conflictDup 1 3 8 10)
theorem t90330_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,5,0,10,2,6] [] [] t90330 = true := by
  decide +kernel
def t90329 : CertTree := (.branch false t127323 [(3,t127324),(5,t127325),(8,t127326)])
theorem t90329_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,5,10,0,2,6] [] [] t90329 = true := by
  dsimp only [t90329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127323_ok,t127324_ok,t127325_ok,t127326_ok]
  decide +kernel
def t90328 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t90328_ok : checkTreeNode 12 85 11 [1,3,9,0,7,10,5,0,0,2,6] [] [] t90328 = true := by
  decide +kernel
def t90327 : CertTree := (.dual 6 [(1,p 0xbaa4a0e4473143188)] [])
theorem t90327_ok : checkTreeNode 12 85 11 [1,3,9,10,7,0,5,0,0,2,6] [] [] t90327 = true := by
  decide +kernel
def t90326 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t90326_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,5,0,0,2,6] [10] [] t90326 = true := by
  decide +kernel
def t90325 : CertTree := (.dual 10003 [(357,p 0x9a231482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t90325_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,10,9,2,6] [] [] t90325 = true := by
  decide +kernel
def t90324 : CertTree := (.advance 8 10 t127322)
theorem t90324_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,5,0,9,2,6] [] [] t90324 = true := by
  dsimp only [t90324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127322_ok]
  decide +kernel
def t90323 : CertTree := (.conflictDup 3 5 8 11)
theorem t90323_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,5,0,9,2,6] [] [] t90323 = true := by
  decide +kernel
def t90322 : CertTree := (.conflictDup 2 4 8 11)
theorem t90322_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,5,0,9,2,6] [] [] t90322 = true := by
  decide +kernel
def t90321 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t90321_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,0,9,2,6] [10] [] t90321 = true := by
  decide +kernel
def t90320 : CertTree := (.dual 10003 [(357,p 0x9a231482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t90320_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,9,10,2,6] [] [] t90320 = true := by
  decide +kernel
def t90319 : CertTree := (.branch false t127318 [(2,t127319),(4,t127320),(8,t127321)])
theorem t90319_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,5,9,0,2,6] [] [] t90319 = true := by
  dsimp only [t90319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127318_ok,t127319_ok,t127320_ok,t127321_ok]
  decide +kernel
def t90318 : CertTree := (.branch false t127314 [(2,t127315),(5,t127316),(8,t127317)])
theorem t90318_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,5,9,0,2,6] [] [] t90318 = true := by
  dsimp only [t90318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127314_ok,t127315_ok,t127316_ok,t127317_ok]
  decide +kernel
def t90317 : CertTree := (.conflictDup 0 3 6 8)
theorem t90317_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,5,9,0,2,6] [] [] t90317 = true := by
  decide +kernel
def t90316 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90316_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,9,0,2,6] [10] [] t90316 = true := by
  decide +kernel
def t90315 : CertTree := (.branch false t127310 [(2,t127311),(4,t127312),(7,t127313)])
theorem t90315_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,5,0,10,2,6] [] [] t90315 = true := by
  dsimp only [t90315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127310_ok,t127311_ok,t127312_ok,t127313_ok]
  decide +kernel
def t90314 : CertTree := (.branch false t127306 [(2,t127307),(4,t127308),(8,t127309)])
theorem t90314_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,5,10,0,2,6] [] [] t90314 = true := by
  dsimp only [t90314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127306_ok,t127307_ok,t127308_ok,t127309_ok]
  decide +kernel
def t90313 : CertTree := (.branch false t127302 [(2,t127303),(7,t127304),(8,t127305)])
theorem t90313_ok : checkTreeNode 12 85 11 [1,3,0,7,10,9,5,0,0,2,6] [] [] t90313 = true := by
  dsimp only [t90313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127302_ok,t127303_ok,t127304_ok,t127305_ok]
  decide +kernel
def t90312 : CertTree := (.conflictDup 0 3 5 7)
theorem t90312_ok : checkTreeNode 12 85 11 [1,3,10,7,0,9,5,0,0,2,6] [] [] t90312 = true := by
  decide +kernel
def t90311 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90311_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,5,0,0,2,6] [10] [] t90311 = true := by
  decide +kernel
def t90310 : CertTree := (.branch false t127298 [(2,t127299),(5,t127300),(7,t127301)])
theorem t90310_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,5,0,10,2,6] [] [] t90310 = true := by
  dsimp only [t90310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127298_ok,t127299_ok,t127300_ok,t127301_ok]
  decide +kernel
def t90309 : CertTree := (.branch false t127294 [(2,t127295),(5,t127296),(8,t127297)])
theorem t90309_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,5,10,0,2,6] [] [] t90309 = true := by
  dsimp only [t90309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127294_ok,t127295_ok,t127296_ok,t127297_ok]
  decide +kernel
def t90308 : CertTree := (.branch false t127290 [(2,t127291),(7,t127292),(8,t127293)])
theorem t90308_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,5,0,0,2,6] [] [] t90308 = true := by
  dsimp only [t90308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127290_ok,t127291_ok,t127292_ok,t127293_ok]
  decide +kernel
def t90307 : CertTree := (.dual 10003 [(714,p 0xbae520e4473143988),(715,p 0xbaa4a0e4473143988)] [])
theorem t90307_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,5,0,0,2,6] [] [] t90307 = true := by
  decide +kernel
def t90306 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90306_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,5,0,0,2,6] [10] [] t90306 = true := by
  decide +kernel
def t54395 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t54395_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,5,7,9,2,6] [] [] t54395 = true := by
  decide +kernel
def t54394 : CertTree := (.branch false t90376 [(2,t90377),(3,t90378),(4,t90379),(8,t90380)])
theorem t54394_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,5,7,0,2,6] [] [] t54394 = true := by
  dsimp only [t54394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90376_ok,t90377_ok,t90378_ok,t90379_ok,t90380_ok]
  decide +kernel
def t54393 : CertTree := (.branch false t90371 [(2,t90372),(3,t90373),(5,t90374),(8,t90375)])
theorem t54393_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,5,7,0,2,6] [] [] t54393 = true := by
  dsimp only [t54393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90371_ok,t90372_ok,t90373_ok,t90374_ok,t90375_ok]
  decide +kernel
def t54392 : CertTree := (.branch false t90366 [(2,t90367),(4,t90368),(5,t90369),(8,t90370)])
theorem t54392_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,5,7,0,2,6] [] [] t54392 = true := by
  dsimp only [t54392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90366_ok,t90367_ok,t90368_ok,t90369_ok,t90370_ok]
  decide +kernel
def t54391 : CertTree := (.conflictDup 1 3 6 8)
theorem t54391_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,5,7,0,2,6] [] [] t54391 = true := by
  decide +kernel
def t54390 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t54390_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,5,7,0,2,6] [9] [] t54390 = true := by
  decide +kernel
def t54389 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t54389_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,0,9,2,6] [] [] t54389 = true := by
  decide +kernel
def t54388 : CertTree := (.branch false t90361 [(2,t90362),(3,t90363),(4,t90364),(8,t90365)])
theorem t54388_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,9,0,2,6] [] [] t54388 = true := by
  dsimp only [t54388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90361_ok,t90362_ok,t90363_ok,t90364_ok,t90365_ok]
  decide +kernel
def t54387 : CertTree := (.branch false t90356 [(2,t90357),(3,t90358),(7,t90359),(8,t90360)])
theorem t54387_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,5,0,0,2,6] [] [] t54387 = true := by
  dsimp only [t54387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90356_ok,t90357_ok,t90358_ok,t90359_ok,t90360_ok]
  decide +kernel
def t54386 : CertTree := (.branch false t90351 [(2,t90352),(4,t90353),(7,t90354),(8,t90355)])
theorem t54386_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,5,0,0,2,6] [] [] t54386 = true := by
  dsimp only [t54386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90351_ok,t90352_ok,t90353_ok,t90354_ok,t90355_ok]
  decide +kernel
def t54385 : CertTree := (.conflictDup 1 3 5 7)
theorem t54385_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,5,0,0,2,6] [] [] t54385 = true := by
  decide +kernel
def t54384 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t54384_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,5,0,0,2,6] [9] [] t54384 = true := by
  decide +kernel
def t54383 : CertTree := (.branch false t90346 [(2,t90347),(3,t90348),(5,t90349),(7,t90350)])
theorem t54383_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,0,9,2,6] [] [] t54383 = true := by
  dsimp only [t54383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90346_ok,t90347_ok,t90348_ok,t90349_ok,t90350_ok]
  decide +kernel
def t54382 : CertTree := (.branch false t90341 [(2,t90342),(3,t90343),(5,t90344),(8,t90345)])
theorem t54382_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,9,0,2,6] [] [] t54382 = true := by
  dsimp only [t54382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90341_ok,t90342_ok,t90343_ok,t90344_ok,t90345_ok]
  decide +kernel
def t54381 : CertTree := (.branch false t90336 [(2,t90337),(3,t90338),(7,t90339),(8,t90340)])
theorem t54381_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,5,0,0,2,6] [] [] t54381 = true := by
  dsimp only [t54381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90336_ok,t90337_ok,t90338_ok,t90339_ok,t90340_ok]
  decide +kernel
def t54380 : CertTree := (.branch false t90331 [(2,t90332),(5,t90333),(7,t90334),(8,t90335)])
theorem t54380_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,5,0,0,2,6] [] [] t54380 = true := by
  dsimp only [t54380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90331_ok,t90332_ok,t90333_ok,t90334_ok,t90335_ok]
  decide +kernel
def t54379 : CertTree := (.branch false t90326 [(3,t90327),(5,t90328),(7,t90329),(8,t90330)])
theorem t54379_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,5,0,0,2,6] [] [] t54379 = true := by
  dsimp only [t54379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90326_ok,t90327_ok,t90328_ok,t90329_ok,t90330_ok]
  decide +kernel
def t54378 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54378_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,0,0,2,6] [9] [] t54378 = true := by
  decide +kernel
def t54377 : CertTree := (.branch false t90321 [(2,t90322),(4,t90323),(5,t90324),(7,t90325)])
theorem t54377_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,0,9,2,6] [] [] t54377 = true := by
  dsimp only [t54377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90321_ok,t90322_ok,t90323_ok,t90324_ok,t90325_ok]
  decide +kernel
def t54376 : CertTree := (.branch false t90316 [(2,t90317),(4,t90318),(5,t90319),(8,t90320)])
theorem t54376_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,9,0,2,6] [] [] t54376 = true := by
  dsimp only [t54376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90316_ok,t90317_ok,t90318_ok,t90319_ok,t90320_ok]
  decide +kernel
def t54375 : CertTree := (.branch false t90311 [(2,t90312),(4,t90313),(7,t90314),(8,t90315)])
theorem t54375_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,5,0,0,2,6] [] [] t54375 = true := by
  dsimp only [t54375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90311_ok,t90312_ok,t90313_ok,t90314_ok,t90315_ok]
  decide +kernel
def t54374 : CertTree := (.branch false t90306 [(2,t90307),(5,t90308),(7,t90309),(8,t90310)])
theorem t54374_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,5,0,0,2,6] [] [] t54374 = true := by
  dsimp only [t54374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90306_ok,t90307_ok,t90308_ok,t90309_ok,t90310_ok]
  decide +kernel
def t54373 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t54373_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,5,0,0,2,6] [] [] t54373 = true := by
  decide +kernel
def t54372 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54372_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,0,0,2,6] [9] [] t54372 = true := by
  decide +kernel
def t29018 : CertTree := (.branch false t54390 [(2,t54391),(3,t54392),(4,t54393),(5,t54394),(8,t54395)])
theorem t29018_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,5,7,0,2,6] [] [] t29018 = true := by
  dsimp only [t29018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54390_ok,t54391_ok,t54392_ok,t54393_ok,t54394_ok,t54395_ok]
  decide +kernel
def t29017 : CertTree := (.branch false t54384 [(2,t54385),(3,t54386),(4,t54387),(7,t54388),(8,t54389)])
theorem t29017_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,5,0,0,2,6] [] [] t29017 = true := by
  dsimp only [t29017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54384_ok,t54385_ok,t54386_ok,t54387_ok,t54388_ok,t54389_ok]
  decide +kernel
def t29016 : CertTree := (.branch false t54378 [(2,t54379),(3,t54380),(5,t54381),(7,t54382),(8,t54383)])
theorem t29016_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,0,0,2,6] [] [] t29016 = true := by
  dsimp only [t29016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54378_ok,t54379_ok,t54380_ok,t54381_ok,t54382_ok,t54383_ok]
  decide +kernel
def t29015 : CertTree := (.branch false t54372 [(2,t54373),(4,t54374),(5,t54375),(7,t54376),(8,t54377)])
theorem t29015_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,0,0,2,6] [] [] t29015 = true := by
  dsimp only [t29015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54372_ok,t54373_ok,t54374_ok,t54375_ok,t54376_ok,t54377_ok]
  decide +kernel
def t14764 : CertTree := (.advance 9 11 t29018)
theorem t14764_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,7,0,2,6] [] [] t14764 = true := by
  dsimp only [t14764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29018_ok]
  decide +kernel
def t14763 : CertTree := (.advance 9 11 t29017)
theorem t14763_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,5,0,0,2,6] [] [] t14763 = true := by
  dsimp only [t14763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29017_ok]
  decide +kernel
def t14762 : CertTree := (.advance 9 11 t29016)
theorem t14762_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,5,0,0,2,6] [] [] t14762 = true := by
  dsimp only [t14762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29016_ok]
  decide +kernel
def t14761 : CertTree := (.advance 9 11 t29015)
theorem t14761_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,5,0,0,2,6] [] [] t14761 = true := by
  dsimp only [t14761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29015_ok]
  decide +kernel
end Pure12L85
