import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210985 : CertTree := (.conflictDup 2 4 8 11)
theorem t210985_ok : checkTreeNode 12 85 18 [1,3,17,10,5,7,6,8,16,9,2] [] [] t210985 = true := by
  decide +kernel
def t210984 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210984_ok : checkTreeNode 12 85 18 [1,3,0,10,5,7,6,8,16,9,2] [17] [] t210984 = true := by
  decide +kernel
def t210983 : CertTree := (.conflictDup 3 5 8 11)
theorem t210983_ok : checkTreeNode 12 85 18 [1,3,12,17,5,6,8,10,13,7,2] [] [] t210983 = true := by
  decide +kernel
def t210982 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210982_ok : checkTreeNode 12 85 18 [1,3,12,0,5,6,8,10,13,7,2] [17] [] t210982 = true := by
  decide +kernel
def t210445 : CertTree := (.conflictDup 2 4 8 11)
theorem t210445_ok : checkTreeNode 12 85 17 [1,3,16,9,5,7,6,11,15,8,2] [] [] t210445 = true := by
  decide +kernel
def t210444 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210444_ok : checkTreeNode 12 85 17 [1,3,0,9,5,7,6,11,15,8,2] [16] [] t210444 = true := by
  decide +kernel
def t210443 : CertTree := (.branch false t210984 [(2,t210985)])
theorem t210443_ok : checkTreeNode 12 85 17 [1,3,0,10,5,7,6,8,16,9,2] [] [] t210443 = true := by
  dsimp only [t210443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210984_ok,t210985_ok]
  decide +kernel
def t210442 : CertTree := (.conflictDup 2 4 4 8)
theorem t210442_ok : checkTreeNode 12 85 17 [1,3,16,10,5,7,6,8,0,9,2] [] [] t210442 = true := by
  decide +kernel
def t210441 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210441_ok : checkTreeNode 12 85 17 [1,3,0,10,5,7,6,8,0,9,2] [16] [] t210441 = true := by
  decide +kernel
def t210440 : CertTree := (.conflictDup 1 5 7 11)
theorem t210440_ok : checkTreeNode 12 85 17 [1,3,7,16,5,13,6,9,8,12,2] [] [] t210440 = true := by
  decide +kernel
def t210439 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210439_ok : checkTreeNode 12 85 17 [1,3,7,0,5,13,6,9,8,12,2] [16] [] t210439 = true := by
  decide +kernel
def t210438 : CertTree := (.branch false t210982 [(3,t210983)])
theorem t210438_ok : checkTreeNode 12 85 17 [1,3,12,0,5,6,8,10,13,7,2] [] [] t210438 = true := by
  dsimp only [t210438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210982_ok,t210983_ok]
  decide +kernel
def t208934 : CertTree := (.branch false t210444 [(2,t210445)])
theorem t208934_ok : checkTreeNode 12 85 16 [1,3,0,9,5,7,6,11,15,8,2] [] [] t208934 = true := by
  dsimp only [t208934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210444_ok,t210445_ok]
  decide +kernel
def t208933 : CertTree := (.conflictDup 2 4 5 8)
theorem t208933_ok : checkTreeNode 12 85 16 [1,3,15,9,5,7,6,11,0,8,2] [] [] t208933 = true := by
  decide +kernel
def t208932 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208932_ok : checkTreeNode 12 85 16 [1,3,0,9,5,7,6,11,0,8,2] [15] [] t208932 = true := by
  decide +kernel
def t208931 : CertTree := (.branch false t210441 [(2,t210442),(8,t210443)])
theorem t208931_ok : checkTreeNode 12 85 16 [1,3,0,10,5,7,6,8,0,9,2] [] [] t208931 = true := by
  dsimp only [t208931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210441_ok,t210442_ok,t210443_ok]
  decide +kernel
def t208930 : CertTree := (.conflictDup 3 7 8 11)
theorem t208930_ok : checkTreeNode 12 85 16 [1,3,0,7,5,8,6,10,15,9,2] [] [] t208930 = true := by
  decide +kernel
def t208929 : CertTree := (.conflictDup 0 3 4 7)
theorem t208929_ok : checkTreeNode 12 85 16 [1,3,15,7,5,8,6,10,0,9,2] [] [] t208929 = true := by
  decide +kernel
def t208928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208928_ok : checkTreeNode 12 85 16 [1,3,0,7,5,8,6,10,0,9,2] [15] [] t208928 = true := by
  decide +kernel
def t208927 : CertTree := (.branch false t210439 [(3,t210440)])
theorem t208927_ok : checkTreeNode 12 85 16 [1,3,7,0,5,13,6,9,8,12,2] [] [] t208927 = true := by
  dsimp only [t208927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210439_ok,t210440_ok]
  decide +kernel
def t208926 : CertTree := (.advance 0 3 t210438)
theorem t208926_ok : checkTreeNode 12 85 16 [1,3,12,0,5,6,8,10,13,7,2] [] [] t208926 = true := by
  dsimp only [t208926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210438_ok]
  decide +kernel
def t204105 : CertTree := (.conflictDup 3 6 7 9)
theorem t204105_ok : checkTreeNode 12 85 15 [1,3,0,11,5,7,6,14,9,8,2] [] [] t204105 = true := by
  decide +kernel
def t204104 : CertTree := (.conflictDup 1 3 8 10)
theorem t204104_ok : checkTreeNode 12 85 15 [1,3,14,11,5,7,6,0,9,8,2] [] [] t204104 = true := by
  decide +kernel
def t204103 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204103_ok : checkTreeNode 12 85 15 [1,3,0,11,5,7,6,0,9,8,2] [14] [] t204103 = true := by
  decide +kernel
def t204102 : CertTree := (.conflictDup 3 5 8 10)
theorem t204102_ok : checkTreeNode 12 85 15 [1,3,0,14,5,7,6,9,11,8,2] [] [] t204102 = true := by
  decide +kernel
def t204101 : CertTree := (.conflictDup 0 3 4 7)
theorem t204101_ok : checkTreeNode 12 85 15 [1,3,14,0,5,7,6,9,11,8,2] [] [] t204101 = true := by
  decide +kernel
def t204100 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t204100_ok : checkTreeNode 12 85 15 [1,3,0,0,5,7,6,9,11,8,2] [14] [] t204100 = true := by
  decide +kernel
def t204099 : CertTree := (.conflictDup 5 8 8 10)
theorem t204099_ok : checkTreeNode 12 85 15 [1,3,0,11,5,7,6,9,14,8,2] [] [] t204099 = true := by
  decide +kernel
def t204098 : CertTree := (.conflictDup 0 3 4 7)
theorem t204098_ok : checkTreeNode 12 85 15 [1,3,14,11,5,7,6,9,0,8,2] [] [] t204098 = true := by
  decide +kernel
def t204097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204097_ok : checkTreeNode 12 85 15 [1,3,0,11,5,7,6,9,0,8,2] [14] [] t204097 = true := by
  decide +kernel
def t204096 : CertTree := (.branch false t208932 [(2,t208933),(8,t208934)])
theorem t204096_ok : checkTreeNode 12 85 15 [1,3,0,9,5,7,6,11,0,8,2] [] [] t204096 = true := by
  dsimp only [t204096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208932_ok,t208933_ok,t208934_ok]
  decide +kernel
def t204095 : CertTree := (.conflictDup 3 6 7 9)
theorem t204095_ok : checkTreeNode 12 85 15 [1,3,0,10,5,7,6,14,8,9,2] [] [] t204095 = true := by
  decide +kernel
def t204094 : CertTree := (.conflictDup 1 3 8 10)
theorem t204094_ok : checkTreeNode 12 85 15 [1,3,14,10,5,7,6,0,8,9,2] [] [] t204094 = true := by
  decide +kernel
def t204093 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204093_ok : checkTreeNode 12 85 15 [1,3,0,10,5,7,6,0,8,9,2] [14] [] t204093 = true := by
  decide +kernel
def t204092 : CertTree := (.advance 3 5 t208931)
theorem t204092_ok : checkTreeNode 12 85 15 [1,3,0,10,5,7,6,8,0,9,2] [] [] t204092 = true := by
  dsimp only [t204092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208931_ok]
  decide +kernel
def t204091 : CertTree := (.branch false t208928 [(2,t208929),(8,t208930)])
theorem t204091_ok : checkTreeNode 12 85 15 [1,3,0,7,5,8,6,10,0,9,2] [] [] t204091 = true := by
  dsimp only [t204091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208928_ok,t208929_ok,t208930_ok]
  decide +kernel
def t204090 : CertTree := (.advance 6 8 t208927)
theorem t204090_ok : checkTreeNode 12 85 15 [1,3,7,0,5,13,6,9,8,12,2] [] [] t204090 = true := by
  dsimp only [t204090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208927_ok]
  decide +kernel
def t204089 : CertTree := (.conflictDup 1 3 8 11)
theorem t204089_ok : checkTreeNode 12 85 15 [1,3,14,13,5,6,10,12,8,7,2] [] [] t204089 = true := by
  decide +kernel
def t204088 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204088_ok : checkTreeNode 12 85 15 [1,3,0,13,5,6,10,12,8,7,2] [14] [] t204088 = true := by
  decide +kernel
def t204087 : CertTree := (.advance 1 3 t208926)
theorem t204087_ok : checkTreeNode 12 85 15 [1,3,12,0,5,6,8,10,13,7,2] [] [] t204087 = true := by
  dsimp only [t204087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208926_ok]
  decide +kernel
def t204086 : CertTree := (.conflictDup 4 7 8 11)
theorem t204086_ok : checkTreeNode 12 85 15 [1,3,0,8,5,6,12,10,14,7,2] [] [] t204086 = true := by
  decide +kernel
def t204085 : CertTree := (.conflictDup 2 4 6 8)
theorem t204085_ok : checkTreeNode 12 85 15 [1,3,14,8,5,6,12,10,0,7,2] [] [] t204085 = true := by
  decide +kernel
def t204084 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204084_ok : checkTreeNode 12 85 15 [1,3,0,8,5,6,12,10,0,7,2] [14] [] t204084 = true := by
  decide +kernel
def t204083 : CertTree := (.conflictDup 4 7 8 10)
theorem t204083_ok : checkTreeNode 12 85 15 [1,3,0,8,5,6,10,12,14,7,2] [] [] t204083 = true := by
  decide +kernel
def t204082 : CertTree := (.conflictDup 2 4 6 8)
theorem t204082_ok : checkTreeNode 12 85 15 [1,3,14,8,5,6,10,12,0,7,2] [] [] t204082 = true := by
  decide +kernel
def t204081 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204081_ok : checkTreeNode 12 85 15 [1,3,0,8,5,6,10,12,0,7,2] [14] [] t204081 = true := by
  decide +kernel
def t192554 : CertTree := (.branch false t204103 [(2,t204104),(7,t204105)])
theorem t192554_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,6,0,9,8,2] [] [] t192554 = true := by
  dsimp only [t192554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204103_ok,t204104_ok,t204105_ok]
  decide +kernel
def t192553 : CertTree := (.branch false t204100 [(2,t204101),(3,t204102)])
theorem t192553_ok : checkTreeNode 12 85 14 [1,3,0,0,5,7,6,9,11,8,2] [] [] t192553 = true := by
  dsimp only [t192553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204100_ok,t204101_ok,t204102_ok]
  decide +kernel
def t192552 : CertTree := (.branch false t204097 [(2,t204098),(8,t204099)])
theorem t192552_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,6,9,0,8,2] [] [] t192552 = true := by
  dsimp only [t192552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204097_ok,t204098_ok,t204099_ok]
  decide +kernel
def t192551 : CertTree := (.advance 3 5 t204096)
theorem t192551_ok : checkTreeNode 12 85 14 [1,3,0,9,5,7,6,11,0,8,2] [] [] t192551 = true := by
  dsimp only [t192551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204096_ok]
  decide +kernel
def t192550 : CertTree := (.branch false t204093 [(2,t204094),(7,t204095)])
theorem t192550_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,6,0,8,9,2] [] [] t192550 = true := by
  dsimp only [t192550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204093_ok,t204094_ok,t204095_ok]
  decide +kernel
def t192549 : CertTree := (.advance 6 8 t204092)
theorem t192549_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,6,8,0,9,2] [] [] t192549 = true := by
  dsimp only [t192549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204092_ok]
  decide +kernel
def t192548 : CertTree := (.conflictDup 5 7 8 10)
theorem t192548_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,6,9,11,8,2] [] [] t192548 = true := by
  decide +kernel
def t192547 : CertTree := (.conflictDup 1 5 7 10)
theorem t192547_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,6,9,11,8,2] [] [] t192547 = true := by
  decide +kernel
def t192546 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192546_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,6,9,11,8,2] [13] [] t192546 = true := by
  decide +kernel
def t192545 : CertTree := (.conflictDup 3 6 8 11)
theorem t192545_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,6,9,13,8,2] [] [] t192545 = true := by
  decide +kernel
def t192544 : CertTree := (.conflictDup 0 3 5 7)
theorem t192544_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,6,9,0,8,2] [] [] t192544 = true := by
  decide +kernel
def t192543 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192543_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,6,9,0,8,2] [13] [] t192543 = true := by
  decide +kernel
def t192542 : CertTree := (.conflictDup 3 6 8 10)
theorem t192542_ok : checkTreeNode 12 85 14 [1,3,0,7,5,9,6,11,13,8,2] [] [] t192542 = true := by
  decide +kernel
def t192541 : CertTree := (.conflictDup 0 3 6 8)
theorem t192541_ok : checkTreeNode 12 85 14 [1,3,13,7,5,9,6,11,0,8,2] [] [] t192541 = true := by
  decide +kernel
def t192540 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192540_ok : checkTreeNode 12 85 14 [1,3,0,7,5,9,6,11,0,8,2] [13] [] t192540 = true := by
  decide +kernel
def t192539 : CertTree := (.conflictDup 5 7 8 11)
theorem t192539_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,6,10,8,9,2] [] [] t192539 = true := by
  decide +kernel
def t192538 : CertTree := (.conflictDup 0 3 8 10)
theorem t192538_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,6,10,8,9,2] [] [] t192538 = true := by
  decide +kernel
def t192537 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192537_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,6,10,8,9,2] [13] [] t192537 = true := by
  decide +kernel
def t192536 : CertTree := (.conflictDup 6 8 8 11)
theorem t192536_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,6,13,8,9,2] [] [] t192536 = true := by
  decide +kernel
def t192535 : CertTree := (.conflictDup 0 3 8 10)
theorem t192535_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,6,0,8,9,2] [] [] t192535 = true := by
  decide +kernel
def t192534 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192534_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,6,0,8,9,2] [13] [] t192534 = true := by
  decide +kernel
def t192533 : CertTree := (.conflictDup 5 7 8 10)
theorem t192533_ok : checkTreeNode 12 85 14 [1,3,0,7,5,13,6,8,10,9,2] [] [] t192533 = true := by
  decide +kernel
def t192532 : CertTree := (.conflictDup 0 5 7 11)
theorem t192532_ok : checkTreeNode 12 85 14 [1,3,13,7,5,0,6,8,10,9,2] [] [] t192532 = true := by
  decide +kernel
def t192531 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192531_ok : checkTreeNode 12 85 14 [1,3,0,7,5,0,6,8,10,9,2] [13] [] t192531 = true := by
  decide +kernel
def t192530 : CertTree := (.conflictDup 5 8 8 11)
theorem t192530_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,6,8,13,9,2] [] [] t192530 = true := by
  decide +kernel
def t192529 : CertTree := (.conflictDup 0 4 5 8)
theorem t192529_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,6,8,0,9,2] [] [] t192529 = true := by
  decide +kernel
def t192528 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192528_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,6,8,0,9,2] [13] [] t192528 = true := by
  decide +kernel
def t192527 : CertTree := (.advance 5 7 t204091)
theorem t192527_ok : checkTreeNode 12 85 14 [1,3,0,7,5,8,6,10,0,9,2] [] [] t192527 = true := by
  dsimp only [t192527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204091_ok]
  decide +kernel
def t192526 : CertTree := (.advance 9 11 t204090)
theorem t192526_ok : checkTreeNode 12 85 14 [1,3,7,0,5,13,6,9,8,12,2] [] [] t192526 = true := by
  dsimp only [t192526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204090_ok]
  decide +kernel
def t192525 : CertTree := (.conflictDup 2 4 8 10)
theorem t192525_ok : checkTreeNode 12 85 14 [1,3,7,13,5,0,6,9,8,12,2] [] [] t192525 = true := by
  decide +kernel
def t192524 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t192524_ok : checkTreeNode 12 85 14 [1,3,7,0,5,0,6,9,8,12,2] [13] [] t192524 = true := by
  decide +kernel
def t192523 : CertTree := (.branch false t204088 [(2,t204089)])
theorem t192523_ok : checkTreeNode 12 85 14 [1,3,0,13,5,6,10,12,8,7,2] [] [] t192523 = true := by
  dsimp only [t192523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204088_ok,t204089_ok]
  decide +kernel
def t192522 : CertTree := (.conflictDup 0 3 8 11)
theorem t192522_ok : checkTreeNode 12 85 14 [1,3,13,0,5,6,10,12,8,7,2] [] [] t192522 = true := by
  decide +kernel
def t192521 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192521_ok : checkTreeNode 12 85 14 [1,3,0,0,5,6,10,12,8,7,2] [13] [] t192521 = true := by
  decide +kernel
def t192520 : CertTree := (.conflictDup 5 7 8 11)
theorem t192520_ok : checkTreeNode 12 85 14 [1,3,12,0,5,6,13,8,10,7,2] [] [] t192520 = true := by
  decide +kernel
def t192519 : CertTree := (.conflictDup 2 4 7 10)
theorem t192519_ok : checkTreeNode 12 85 14 [1,3,12,13,5,6,0,8,10,7,2] [] [] t192519 = true := by
  decide +kernel
def t192518 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t192518_ok : checkTreeNode 12 85 14 [1,3,12,0,5,6,0,8,10,7,2] [13] [] t192518 = true := by
  decide +kernel
def t192517 : CertTree := (.conflictDup 4 7 7 9)
theorem t192517_ok : checkTreeNode 12 85 14 [1,3,0,12,5,6,10,8,13,7,2] [] [] t192517 = true := by
  decide +kernel
def t192516 : CertTree := (.conflictDup 1 3 5 7)
theorem t192516_ok : checkTreeNode 12 85 14 [1,3,13,12,5,6,10,8,0,7,2] [] [] t192516 = true := by
  decide +kernel
def t192515 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192515_ok : checkTreeNode 12 85 14 [1,3,0,12,5,6,10,8,0,7,2] [13] [] t192515 = true := by
  decide +kernel
def t192514 : CertTree := (.conflictDup 6 8 8 10)
theorem t192514_ok : checkTreeNode 12 85 14 [1,3,0,10,5,6,12,8,13,7,2] [] [] t192514 = true := by
  decide +kernel
def t192513 : CertTree := (.conflictDup 1 4 5 8)
theorem t192513_ok : checkTreeNode 12 85 14 [1,3,13,10,5,6,12,8,0,7,2] [] [] t192513 = true := by
  decide +kernel
def t192512 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192512_ok : checkTreeNode 12 85 14 [1,3,0,10,5,6,12,8,0,7,2] [13] [] t192512 = true := by
  decide +kernel
def t192511 : CertTree := (.conflictDup 3 6 7 9)
theorem t192511_ok : checkTreeNode 12 85 14 [1,3,0,12,5,6,8,10,13,7,2] [] [] t192511 = true := by
  decide +kernel
def t192510 : CertTree := (.conflictDup 0 4 4 8)
theorem t192510_ok : checkTreeNode 12 85 14 [1,3,13,12,5,6,8,10,0,7,2] [] [] t192510 = true := by
  decide +kernel
def t192509 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192509_ok : checkTreeNode 12 85 14 [1,3,0,12,5,6,8,10,0,7,2] [13] [] t192509 = true := by
  decide +kernel
def t192508 : CertTree := (.advance 5 7 t204087)
theorem t192508_ok : checkTreeNode 12 85 14 [1,3,12,0,5,6,8,10,13,7,2] [] [] t192508 = true := by
  dsimp only [t192508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204087_ok]
  decide +kernel
def t192507 : CertTree := (.conflictDup 3 5 6 8)
theorem t192507_ok : checkTreeNode 12 85 14 [1,3,12,13,5,6,8,10,0,7,2] [] [] t192507 = true := by
  decide +kernel
def t192506 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192506_ok : checkTreeNode 12 85 14 [1,3,12,0,5,6,8,10,0,7,2] [13] [] t192506 = true := by
  decide +kernel
def t192505 : CertTree := (.conflictDup 6 8 8 10)
theorem t192505_ok : checkTreeNode 12 85 14 [1,3,0,10,5,6,8,12,13,7,2] [] [] t192505 = true := by
  decide +kernel
def t192504 : CertTree := (.conflictDup 1 4 5 8)
theorem t192504_ok : checkTreeNode 12 85 14 [1,3,13,10,5,6,8,12,0,7,2] [] [] t192504 = true := by
  decide +kernel
def t192503 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192503_ok : checkTreeNode 12 85 14 [1,3,0,10,5,6,8,12,0,7,2] [13] [] t192503 = true := by
  decide +kernel
def t192502 : CertTree := (.branch false t204084 [(2,t204085),(8,t204086)])
theorem t192502_ok : checkTreeNode 12 85 14 [1,3,0,8,5,6,12,10,0,7,2] [] [] t192502 = true := by
  dsimp only [t192502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204084_ok,t204085_ok,t204086_ok]
  decide +kernel
def t192501 : CertTree := (.branch false t204081 [(2,t204082),(8,t204083)])
theorem t192501_ok : checkTreeNode 12 85 14 [1,3,0,8,5,6,10,12,0,7,2] [] [] t192501 = true := by
  dsimp only [t192501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204081_ok,t204082_ok,t204083_ok]
  decide +kernel
def t168991 : CertTree := (.advance 5 7 t192554)
theorem t168991_ok : checkTreeNode 12 85 13 [1,3,0,11,5,7,6,0,9,8,2] [] [] t168991 = true := by
  dsimp only [t168991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192554_ok]
  decide +kernel
def t168990 : CertTree := (.advance 5 7 t192553)
theorem t168990_ok : checkTreeNode 12 85 13 [1,3,0,0,5,7,6,9,11,8,2] [] [] t168990 = true := by
  dsimp only [t168990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192553_ok]
  decide +kernel
def t168989 : CertTree := (.advance 5 7 t192552)
theorem t168989_ok : checkTreeNode 12 85 13 [1,3,0,11,5,7,6,9,0,8,2] [] [] t168989 = true := by
  dsimp only [t168989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192552_ok]
  decide +kernel
def t168988 : CertTree := (.advance 5 7 t192551)
theorem t168988_ok : checkTreeNode 12 85 13 [1,3,0,9,5,7,6,11,0,8,2] [] [] t168988 = true := by
  dsimp only [t168988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192551_ok]
  decide +kernel
def t168987 : CertTree := (.advance 5 7 t192550)
theorem t168987_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,6,0,8,9,2] [] [] t168987 = true := by
  dsimp only [t168987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192550_ok]
  decide +kernel
def t168986 : CertTree := (.advance 5 7 t192549)
theorem t168986_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,6,8,0,9,2] [] [] t168986 = true := by
  dsimp only [t168986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192549_ok]
  decide +kernel
def t168985 : CertTree := (.branch false t192546 [(2,t192547),(5,t192548)])
theorem t168985_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,6,9,11,8,2] [] [] t168985 = true := by
  dsimp only [t168985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192546_ok,t192547_ok,t192548_ok]
  decide +kernel
def t168984 : CertTree := (.branch false t192543 [(2,t192544),(8,t192545)])
theorem t168984_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,6,9,0,8,2] [] [] t168984 = true := by
  dsimp only [t168984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192543_ok,t192544_ok,t192545_ok]
  decide +kernel
def t168983 : CertTree := (.branch false t192540 [(2,t192541),(8,t192542)])
theorem t168983_ok : checkTreeNode 12 85 13 [1,3,0,7,5,9,6,11,0,8,2] [] [] t168983 = true := by
  dsimp only [t168983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192540_ok,t192541_ok,t192542_ok]
  decide +kernel
def t168982 : CertTree := (.branch false t192537 [(2,t192538),(5,t192539)])
theorem t168982_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,6,10,8,9,2] [] [] t168982 = true := by
  dsimp only [t168982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192537_ok,t192538_ok,t192539_ok]
  decide +kernel
def t168981 : CertTree := (.branch false t192534 [(2,t192535),(7,t192536)])
theorem t168981_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,6,0,8,9,2] [] [] t168981 = true := by
  dsimp only [t168981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192534_ok,t192535_ok,t192536_ok]
  decide +kernel
def t168980 : CertTree := (.branch false t192531 [(2,t192532),(5,t192533)])
theorem t168980_ok : checkTreeNode 12 85 13 [1,3,0,7,5,0,6,8,10,9,2] [] [] t168980 = true := by
  dsimp only [t168980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192531_ok,t192532_ok,t192533_ok]
  decide +kernel
def t168979 : CertTree := (.branch false t192528 [(2,t192529),(8,t192530)])
theorem t168979_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,6,8,0,9,2] [] [] t168979 = true := by
  dsimp only [t168979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192528_ok,t192529_ok,t192530_ok]
  decide +kernel
def t168978 : CertTree := (.advance 4 6 t192527)
theorem t168978_ok : checkTreeNode 12 85 13 [1,3,0,7,5,8,6,10,0,9,2] [] [] t168978 = true := by
  dsimp only [t168978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192527_ok]
  decide +kernel
def t168977 : CertTree := (.branch false t192524 [(3,t192525),(5,t192526)])
theorem t168977_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,6,9,8,12,2] [] [] t168977 = true := by
  dsimp only [t168977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192524_ok,t192525_ok,t192526_ok]
  decide +kernel
def t168976 : CertTree := (.conflictDup 4 6 7 9)
theorem t168976_ok : checkTreeNode 12 85 13 [1,3,7,0,5,12,6,9,8,0,2] [] [] t168976 = true := by
  decide +kernel
def t168975 : CertTree := (.conflictDup 3 5 7 9)
theorem t168975_ok : checkTreeNode 12 85 13 [1,3,7,12,5,0,6,9,8,0,2] [] [] t168975 = true := by
  decide +kernel
def t168974 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t168974_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,6,9,8,0,2] [12] [] t168974 = true := by
  decide +kernel
def t168973 : CertTree := (.conflictDup 4 6 9 11)
theorem t168973_ok : checkTreeNode 12 85 13 [1,3,7,0,5,9,6,0,8,12,2] [] [] t168973 = true := by
  decide +kernel
def t168972 : CertTree := (.conflictDup 4 7 7 9)
theorem t168972_ok : checkTreeNode 12 85 13 [1,3,7,0,5,9,6,12,8,0,2] [] [] t168972 = true := by
  decide +kernel
def t168971 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t168971_ok : checkTreeNode 12 85 13 [1,3,7,12,5,9,6,0,8,0,2] [] [] t168971 = true := by
  decide +kernel
def t168970 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t168970_ok : checkTreeNode 12 85 13 [1,3,7,0,5,9,6,0,8,0,2] [12] [] t168970 = true := by
  decide +kernel
def t168969 : CertTree := (.conflictDup 6 8 9 11)
theorem t168969_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,6,8,9,12,2] [] [] t168969 = true := by
  decide +kernel
def t168968 : CertTree := (.conflictDup 4 6 7 9)
theorem t168968_ok : checkTreeNode 12 85 13 [1,3,7,0,5,12,6,8,9,0,2] [] [] t168968 = true := by
  decide +kernel
def t168967 : CertTree := (.conflictDup 3 5 7 9)
theorem t168967_ok : checkTreeNode 12 85 13 [1,3,7,12,5,0,6,8,9,0,2] [] [] t168967 = true := by
  decide +kernel
def t168966 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t168966_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,6,8,9,0,2] [12] [] t168966 = true := by
  decide +kernel
def t168965 : CertTree := (.conflictDup 5 7 7 9)
theorem t168965_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,12,10,8,7,2] [] [] t168965 = true := by
  decide +kernel
def t168964 : CertTree := (.conflictDup 3 5 8 11)
theorem t168964_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,0,10,8,7,2] [] [] t168964 = true := by
  decide +kernel
def t168963 : CertTree := (.conflictDup 1 3 8 10)
theorem t168963_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,0,10,8,7,2] [] [] t168963 = true := by
  decide +kernel
def t168962 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t168962_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,0,10,8,7,2] [12] [] t168962 = true := by
  decide +kernel
def t168961 : CertTree := (.branch false t192521 [(2,t192522),(3,t192523)])
theorem t168961_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,10,12,8,7,2] [] [] t168961 = true := by
  dsimp only [t168961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192521_ok,t192522_ok,t192523_ok]
  decide +kernel
def t168960 : CertTree := (.conflictDup 3 5 8 11)
theorem t168960_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,10,0,8,7,2] [] [] t168960 = true := by
  decide +kernel
def t168959 : CertTree := (.conflictDup 1 3 8 10)
theorem t168959_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,10,0,8,7,2] [] [] t168959 = true := by
  decide +kernel
def t168958 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t168958_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,10,0,8,7,2] [12] [] t168958 = true := by
  decide +kernel
def t168957 : CertTree := (.conflictDup 5 7 7 9)
theorem t168957_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,12,8,10,7,2] [] [] t168957 = true := by
  decide +kernel
def t168956 : CertTree := (.conflictDup 3 5 8 10)
theorem t168956_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,0,8,10,7,2] [] [] t168956 = true := by
  decide +kernel
def t168955 : CertTree := (.branch false t192518 [(3,t192519),(6,t192520)])
theorem t168955_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,0,8,10,7,2] [] [] t168955 = true := by
  dsimp only [t168955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192518_ok,t192519_ok,t192520_ok]
  decide +kernel
def t168954 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t168954_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,0,8,10,7,2] [12] [] t168954 = true := by
  decide +kernel
def t168953 : CertTree := (.conflictDup 4 7 8 11)
theorem t168953_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,10,8,12,7,2] [] [] t168953 = true := by
  decide +kernel
def t168952 : CertTree := (.branch false t192515 [(2,t192516),(8,t192517)])
theorem t168952_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,10,8,0,7,2] [] [] t168952 = true := by
  dsimp only [t168952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192515_ok,t192516_ok,t192517_ok]
  decide +kernel
def t168951 : CertTree := (.conflictDup 0 3 5 7)
theorem t168951_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,10,8,0,7,2] [] [] t168951 = true := by
  decide +kernel
def t168950 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168950_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,10,8,0,7,2] [12] [] t168950 = true := by
  decide +kernel
def t168949 : CertTree := (.conflictDup 3 6 8 11)
theorem t168949_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,0,8,12,7,2] [] [] t168949 = true := by
  decide +kernel
def t168948 : CertTree := (.branch false t192512 [(2,t192513),(8,t192514)])
theorem t168948_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,12,8,0,7,2] [] [] t168948 = true := by
  dsimp only [t168948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192512_ok,t192513_ok,t192514_ok]
  decide +kernel
def t168947 : CertTree := (.conflictDup 1 3 3 5)
theorem t168947_ok : checkTreeNode 12 85 13 [1,3,12,10,5,6,0,8,0,7,2] [] [] t168947 = true := by
  decide +kernel
def t168946 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168946_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,0,8,0,7,2] [12] [] t168946 = true := by
  decide +kernel
def t168945 : CertTree := (.conflictDup 4 7 8 10)
theorem t168945_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,8,10,12,7,2] [] [] t168945 = true := by
  decide +kernel
def t168944 : CertTree := (.branch false t192509 [(2,t192510),(8,t192511)])
theorem t168944_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,8,10,0,7,2] [] [] t168944 = true := by
  dsimp only [t168944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192509_ok,t192510_ok,t192511_ok]
  decide +kernel
def t168943 : CertTree := (.branch false t192506 [(3,t192507),(8,t192508)])
theorem t168943_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,8,10,0,7,2] [] [] t168943 = true := by
  dsimp only [t168943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192506_ok,t192507_ok,t192508_ok]
  decide +kernel
def t168942 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168942_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,8,10,0,7,2] [12] [] t168942 = true := by
  decide +kernel
def t168941 : CertTree := (.conflictDup 3 6 8 11)
theorem t168941_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,8,0,12,7,2] [] [] t168941 = true := by
  decide +kernel
def t168940 : CertTree := (.branch false t192503 [(2,t192504),(8,t192505)])
theorem t168940_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,8,12,0,7,2] [] [] t168940 = true := by
  dsimp only [t168940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192503_ok,t192504_ok,t192505_ok]
  decide +kernel
def t168939 : CertTree := (.conflictDup 1 3 3 5)
theorem t168939_ok : checkTreeNode 12 85 13 [1,3,12,10,5,6,8,0,0,7,2] [] [] t168939 = true := by
  decide +kernel
def t168938 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168938_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,8,0,0,7,2] [12] [] t168938 = true := by
  decide +kernel
def t168937 : CertTree := (.conflictDup 3 6 8 10)
theorem t168937_ok : checkTreeNode 12 85 13 [1,3,0,8,5,6,0,10,12,7,2] [] [] t168937 = true := by
  decide +kernel
def t168936 : CertTree := (.advance 3 5 t192502)
theorem t168936_ok : checkTreeNode 12 85 13 [1,3,0,8,5,6,12,10,0,7,2] [] [] t168936 = true := by
  dsimp only [t168936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192502_ok]
  decide +kernel
def t168935 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t168935_ok : checkTreeNode 12 85 13 [1,3,12,8,5,6,0,10,0,7,2] [] [] t168935 = true := by
  decide +kernel
def t168934 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168934_ok : checkTreeNode 12 85 13 [1,3,0,8,5,6,0,10,0,7,2] [12] [] t168934 = true := by
  decide +kernel
def t168933 : CertTree := (.conflictDup 4 7 8 11)
theorem t168933_ok : checkTreeNode 12 85 13 [1,3,0,8,5,6,10,0,12,7,2] [] [] t168933 = true := by
  decide +kernel
def t168932 : CertTree := (.advance 3 5 t192501)
theorem t168932_ok : checkTreeNode 12 85 13 [1,3,0,8,5,6,10,12,0,7,2] [] [] t168932 = true := by
  dsimp only [t168932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192501_ok]
  decide +kernel
def t168931 : CertTree := (.conflictDup 0 3 5 7)
theorem t168931_ok : checkTreeNode 12 85 13 [1,3,12,8,5,6,10,0,0,7,2] [] [] t168931 = true := by
  decide +kernel
def t168930 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168930_ok : checkTreeNode 12 85 13 [1,3,0,8,5,6,10,0,0,7,2] [12] [] t168930 = true := by
  decide +kernel
def t133538 : CertTree := (.conflictDup 6 8 8 10)
theorem t133538_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,6,11,9,8,2] [] [] t133538 = true := by
  decide +kernel
def t133537 : CertTree := (.advance 4 6 t168991)
theorem t133537_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,6,0,9,8,2] [] [] t133537 = true := by
  dsimp only [t133537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168991_ok]
  decide +kernel
def t133536 : CertTree := (.dual 4 [(2,p 0x94202908)] [])
theorem t133536_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,6,0,9,8,2] [] [] t133536 = true := by
  decide +kernel
def t133535 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t133535_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,6,0,9,8,2] [11] [] t133535 = true := by
  decide +kernel
def t133534 : CertTree := (.advance 4 6 t168990)
theorem t133534_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,6,9,11,8,2] [] [] t133534 = true := by
  dsimp only [t133534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168990_ok]
  decide +kernel
def t133533 : CertTree := (.advance 4 6 t168989)
theorem t133533_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,6,9,0,8,2] [] [] t133533 = true := by
  dsimp only [t133533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168989_ok]
  decide +kernel
def t133532 : CertTree := (.conflictDup 0 3 6 8)
theorem t133532_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,6,9,0,8,2] [] [] t133532 = true := by
  decide +kernel
def t133531 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133531_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,6,9,0,8,2] [11] [] t133531 = true := by
  decide +kernel
def t133530 : CertTree := (.conflictDup 3 6 8 11)
theorem t133530_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,6,0,11,8,2] [] [] t133530 = true := by
  decide +kernel
def t133529 : CertTree := (.advance 4 6 t168988)
theorem t133529_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,6,11,0,8,2] [] [] t133529 = true := by
  dsimp only [t133529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168988_ok]
  decide +kernel
def t133528 : CertTree := (.conflictDup 1 3 3 5)
theorem t133528_ok : checkTreeNode 12 85 12 [1,3,11,9,5,7,6,0,0,8,2] [] [] t133528 = true := by
  decide +kernel
def t133527 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133527_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,6,0,0,8,2] [11] [] t133527 = true := by
  decide +kernel
def t133526 : CertTree := (.advance 4 6 t168987)
theorem t133526_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,6,0,8,9,2] [] [] t133526 = true := by
  dsimp only [t133526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168987_ok]
  decide +kernel
def t133525 : CertTree := (.advance 4 6 t168986)
theorem t133525_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,6,8,0,9,2] [] [] t133525 = true := by
  dsimp only [t133525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168986_ok]
  decide +kernel
def t133524 : CertTree := (.conflictDup 6 8 8 10)
theorem t133524_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,6,11,9,8,2] [] [] t133524 = true := by
  decide +kernel
def t133523 : CertTree := (.conflictDup 5 7 8 10)
theorem t133523_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,6,0,9,8,2] [] [] t133523 = true := by
  decide +kernel
def t133522 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t133522_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,6,0,9,8,2] [] [] t133522 = true := by
  decide +kernel
def t133521 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133521_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,6,0,9,8,2] [11] [] t133521 = true := by
  decide +kernel
def t133520 : CertTree := (.advance 3 5 t168985)
theorem t133520_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,6,9,11,8,2] [] [] t133520 = true := by
  dsimp only [t133520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168985_ok]
  decide +kernel
def t133519 : CertTree := (.advance 3 5 t168984)
theorem t133519_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,6,9,0,8,2] [] [] t133519 = true := by
  dsimp only [t133519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168984_ok]
  decide +kernel
def t133518 : CertTree := (.conflictDup 0 3 6 8)
theorem t133518_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,6,9,0,8,2] [] [] t133518 = true := by
  decide +kernel
def t133517 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133517_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,6,9,0,8,2] [11] [] t133517 = true := by
  decide +kernel
def t133516 : CertTree := (.conflictDup 3 6 8 11)
theorem t133516_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,6,0,11,8,2] [] [] t133516 = true := by
  decide +kernel
def t133515 : CertTree := (.advance 3 5 t168983)
theorem t133515_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,6,11,0,8,2] [] [] t133515 = true := by
  dsimp only [t133515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168983_ok]
  decide +kernel
def t133514 : CertTree := (.conflictDup 0 3 5 7)
theorem t133514_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,6,0,0,8,2] [] [] t133514 = true := by
  decide +kernel
def t133513 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133513_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,6,0,0,8,2] [11] [] t133513 = true := by
  decide +kernel
def t133512 : CertTree := (.advance 3 5 t168982)
theorem t133512_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,6,10,8,9,2] [] [] t133512 = true := by
  dsimp only [t133512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168982_ok]
  decide +kernel
def t133511 : CertTree := (.advance 3 5 t168981)
theorem t133511_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,6,0,8,9,2] [] [] t133511 = true := by
  dsimp only [t133511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168981_ok]
  decide +kernel
def t133510 : CertTree := (.advance 3 5 t168980)
theorem t133510_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,6,8,10,9,2] [] [] t133510 = true := by
  dsimp only [t133510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168980_ok]
  decide +kernel
def t133509 : CertTree := (.advance 3 5 t168979)
theorem t133509_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,6,8,0,9,2] [] [] t133509 = true := by
  dsimp only [t133509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168979_ok]
  decide +kernel
def t133508 : CertTree := (.advance 3 5 t168978)
theorem t133508_ok : checkTreeNode 12 85 12 [1,3,0,7,5,8,6,10,0,9,2] [] [] t133508 = true := by
  dsimp only [t133508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168978_ok]
  decide +kernel
def t133507 : CertTree := (.branch false t168974 [(3,t168975),(5,t168976),(9,t168977)])
theorem t133507_ok : checkTreeNode 12 85 12 [1,3,7,0,5,0,6,9,8,0,2] [] [] t133507 = true := by
  dsimp only [t133507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168974_ok,t168975_ok,t168976_ok,t168977_ok]
  decide +kernel
def t133506 : CertTree := (.branch false t168970 [(3,t168971),(7,t168972),(9,t168973)])
theorem t133506_ok : checkTreeNode 12 85 12 [1,3,7,0,5,9,6,0,8,0,2] [] [] t133506 = true := by
  dsimp only [t133506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168970_ok,t168971_ok,t168972_ok,t168973_ok]
  decide +kernel
def t133505 : CertTree := (.branch false t168966 [(3,t168967),(5,t168968),(9,t168969)])
theorem t133505_ok : checkTreeNode 12 85 12 [1,3,7,0,5,0,6,8,9,0,2] [] [] t133505 = true := by
  dsimp only [t133505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168966_ok,t168967_ok,t168968_ok,t168969_ok]
  decide +kernel
def t133504 : CertTree := (.branch false t168962 [(2,t168963),(3,t168964),(6,t168965)])
theorem t133504_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,0,10,8,7,2] [] [] t133504 = true := by
  dsimp only [t133504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168962_ok,t168963_ok,t168964_ok,t168965_ok]
  decide +kernel
def t133503 : CertTree := (.branch false t168958 [(2,t168959),(3,t168960),(7,t168961)])
theorem t133503_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,10,0,8,7,2] [] [] t133503 = true := by
  dsimp only [t133503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168958_ok,t168959_ok,t168960_ok,t168961_ok]
  decide +kernel
def t133502 : CertTree := (.branch false t168954 [(2,t168955),(3,t168956),(6,t168957)])
theorem t133502_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,0,8,10,7,2] [] [] t133502 = true := by
  dsimp only [t133502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168954_ok,t168955_ok,t168956_ok,t168957_ok]
  decide +kernel
def t133501 : CertTree := (.branch false t168950 [(2,t168951),(3,t168952),(8,t168953)])
theorem t133501_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,10,8,0,7,2] [] [] t133501 = true := by
  dsimp only [t133501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168950_ok,t168951_ok,t168952_ok,t168953_ok]
  decide +kernel
def t133500 : CertTree := (.branch false t168946 [(2,t168947),(6,t168948),(8,t168949)])
theorem t133500_ok : checkTreeNode 12 85 12 [1,3,0,10,5,6,0,8,0,7,2] [] [] t133500 = true := by
  dsimp only [t133500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168946_ok,t168947_ok,t168948_ok,t168949_ok]
  decide +kernel
def t133499 : CertTree := (.branch false t168942 [(2,t168943),(3,t168944),(8,t168945)])
theorem t133499_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,8,10,0,7,2] [] [] t133499 = true := by
  dsimp only [t133499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168942_ok,t168943_ok,t168944_ok,t168945_ok]
  decide +kernel
def t133498 : CertTree := (.branch false t168938 [(2,t168939),(7,t168940),(8,t168941)])
theorem t133498_ok : checkTreeNode 12 85 12 [1,3,0,10,5,6,8,0,0,7,2] [] [] t133498 = true := by
  dsimp only [t133498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168938_ok,t168939_ok,t168940_ok,t168941_ok]
  decide +kernel
def t133497 : CertTree := (.branch false t168934 [(2,t168935),(6,t168936),(8,t168937)])
theorem t133497_ok : checkTreeNode 12 85 12 [1,3,0,8,5,6,0,10,0,7,2] [] [] t133497 = true := by
  dsimp only [t133497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168934_ok,t168935_ok,t168936_ok,t168937_ok]
  decide +kernel
def t133496 : CertTree := (.branch false t168930 [(2,t168931),(7,t168932),(8,t168933)])
theorem t133496_ok : checkTreeNode 12 85 12 [1,3,0,8,5,6,10,0,0,7,2] [] [] t133496 = true := by
  dsimp only [t133496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168930_ok,t168931_ok,t168932_ok,t168933_ok]
  decide +kernel
def t95196 : CertTree := (.branch false t133535 [(2,t133536),(3,t133537),(7,t133538)])
theorem t95196_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,0,9,8,2] [] [] t95196 = true := by
  dsimp only [t95196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133535_ok,t133536_ok,t133537_ok,t133538_ok]
  decide +kernel
def t95195 : CertTree := (.branch false t133531 [(2,t133532),(3,t133533),(8,t133534)])
theorem t95195_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,9,0,8,2] [] [] t95195 = true := by
  dsimp only [t95195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133531_ok,t133532_ok,t133533_ok,t133534_ok]
  decide +kernel
def t95194 : CertTree := (.branch false t133527 [(2,t133528),(7,t133529),(8,t133530)])
theorem t95194_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,6,0,0,8,2] [] [] t95194 = true := by
  dsimp only [t95194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133527_ok,t133528_ok,t133529_ok,t133530_ok]
  decide +kernel
def t95193 : CertTree := (.conflictDup 4 7 7 9)
theorem t95193_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,10,8,9,2] [] [] t95193 = true := by
  decide +kernel
def t95192 : CertTree := (.advance 9 11 t133526)
theorem t95192_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,6,0,8,9,2] [] [] t95192 = true := by
  dsimp only [t95192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133526_ok]
  decide +kernel
def t95191 : CertTree := (.conflictDup 1 3 5 7)
theorem t95191_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,6,0,8,9,2] [] [] t95191 = true := by
  decide +kernel
def t95190 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95190_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,0,8,9,2] [10] [] t95190 = true := by
  decide +kernel
def t95189 : CertTree := (.conflictDup 4 6 9 11)
theorem t95189_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,9,8,10,2] [] [] t95189 = true := by
  decide +kernel
def t95188 : CertTree := (.conflictDup 3 5 6 8)
theorem t95188_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,6,9,8,0,2] [] [] t95188 = true := by
  decide +kernel
def t95187 : CertTree := (.conflictDup 1 3 5 7)
theorem t95187_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,6,9,8,0,2] [] [] t95187 = true := by
  decide +kernel
def t95186 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95186_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,9,8,0,2] [10] [] t95186 = true := by
  decide +kernel
def t95185 : CertTree := (.conflictDup 4 6 9 11)
theorem t95185_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,6,0,8,10,2] [] [] t95185 = true := by
  decide +kernel
def t95184 : CertTree := (.conflictDup 4 7 7 9)
theorem t95184_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,6,10,8,0,2] [] [] t95184 = true := by
  decide +kernel
def t95183 : CertTree := (.conflictDup 1 3 5 7)
theorem t95183_ok : checkTreeNode 12 85 11 [1,3,10,9,5,7,6,0,8,0,2] [] [] t95183 = true := by
  decide +kernel
def t95182 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95182_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,6,0,8,0,2] [10] [] t95182 = true := by
  decide +kernel
def t95181 : CertTree := (.conflictDup 5 8 8 11)
theorem t95181_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,8,10,9,2] [] [] t95181 = true := by
  decide +kernel
def t95180 : CertTree := (.advance 9 11 t133525)
theorem t95180_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,6,8,0,9,2] [] [] t95180 = true := by
  dsimp only [t95180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133525_ok]
  decide +kernel
def t95179 : CertTree := (.conflictDup 0 3 6 8)
theorem t95179_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,6,8,0,9,2] [] [] t95179 = true := by
  decide +kernel
def t95178 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t95178_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,6,8,0,9,2] [10] [] t95178 = true := by
  decide +kernel
def t95177 : CertTree := (.branch false t133521 [(2,t133522),(5,t133523),(7,t133524)])
theorem t95177_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,0,9,8,2] [] [] t95177 = true := by
  dsimp only [t95177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133521_ok,t133522_ok,t133523_ok,t133524_ok]
  decide +kernel
def t95176 : CertTree := (.branch false t133517 [(2,t133518),(5,t133519),(8,t133520)])
theorem t95176_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,9,0,8,2] [] [] t95176 = true := by
  dsimp only [t95176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133517_ok,t133518_ok,t133519_ok,t133520_ok]
  decide +kernel
def t95175 : CertTree := (.branch false t133513 [(2,t133514),(7,t133515),(8,t133516)])
theorem t95175_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,6,0,0,8,2] [] [] t95175 = true := by
  dsimp only [t95175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133513_ok,t133514_ok,t133515_ok,t133516_ok]
  decide +kernel
def t95174 : CertTree := (.advance 9 11 t133512)
theorem t95174_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,10,8,9,2] [] [] t95174 = true := by
  dsimp only [t95174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133512_ok]
  decide +kernel
def t95173 : CertTree := (.advance 9 11 t133511)
theorem t95173_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,6,0,8,9,2] [] [] t95173 = true := by
  dsimp only [t95173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133511_ok]
  decide +kernel
def t95172 : CertTree := (.conflictDup 2 4 8 10)
theorem t95172_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,6,0,8,9,2] [] [] t95172 = true := by
  decide +kernel
def t95171 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95171_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,0,8,9,2] [10] [] t95171 = true := by
  decide +kernel
def t95170 : CertTree := (.conflictDup 3 5 9 11)
theorem t95170_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,9,8,10,2] [] [] t95170 = true := by
  decide +kernel
def t95169 : CertTree := (.conflictDup 4 6 6 8)
theorem t95169_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,6,9,8,0,2] [] [] t95169 = true := by
  decide +kernel
def t95168 : CertTree := (.conflictDup 2 4 7 9)
theorem t95168_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,6,9,8,0,2] [] [] t95168 = true := by
  decide +kernel
def t95167 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95167_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,9,8,0,2] [10] [] t95167 = true := by
  decide +kernel
def t95166 : CertTree := (.conflictDup 3 5 9 11)
theorem t95166_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,6,0,8,10,2] [] [] t95166 = true := by
  decide +kernel
def t95165 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95165_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,6,10,8,0,2] [] [] t95165 = true := by
  decide +kernel
def t95164 : CertTree := (.conflictDup 1 4 4 7)
theorem t95164_ok : checkTreeNode 12 85 11 [1,3,10,7,5,9,6,0,8,0,2] [] [] t95164 = true := by
  decide +kernel
def t95163 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95163_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,6,0,8,0,2] [10] [] t95163 = true := by
  decide +kernel
def t95162 : CertTree := (.advance 9 11 t133510)
theorem t95162_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,8,10,9,2] [] [] t95162 = true := by
  dsimp only [t95162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133510_ok]
  decide +kernel
def t95161 : CertTree := (.advance 9 11 t133509)
theorem t95161_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,6,8,0,9,2] [] [] t95161 = true := by
  dsimp only [t95161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133509_ok]
  decide +kernel
def t95160 : CertTree := (.conflictDup 0 3 6 8)
theorem t95160_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,6,8,0,9,2] [] [] t95160 = true := by
  decide +kernel
def t95159 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t95159_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,8,0,9,2] [10] [] t95159 = true := by
  decide +kernel
def t95158 : CertTree := (.conflictDup 3 5 9 11)
theorem t95158_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,8,9,10,2] [] [] t95158 = true := by
  decide +kernel
def t95157 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95157_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,6,8,9,0,2] [] [] t95157 = true := by
  decide +kernel
def t95156 : CertTree := (.conflictDup 2 4 7 9)
theorem t95156_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,6,8,9,0,2] [] [] t95156 = true := by
  decide +kernel
def t95155 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95155_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,6,8,9,0,2] [10] [] t95155 = true := by
  decide +kernel
def t95154 : CertTree := (.conflictDup 4 7 8 10)
theorem t95154_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,6,0,10,9,2] [] [] t95154 = true := by
  decide +kernel
def t95153 : CertTree := (.advance 9 11 t133508)
theorem t95153_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,6,10,0,9,2] [] [] t95153 = true := by
  dsimp only [t95153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133508_ok]
  decide +kernel
def t95152 : CertTree := (.conflictDup 0 3 5 7)
theorem t95152_ok : checkTreeNode 12 85 11 [1,3,10,7,5,8,6,0,0,9,2] [] [] t95152 = true := by
  decide +kernel
def t95151 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t95151_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,6,0,0,9,2] [10] [] t95151 = true := by
  decide +kernel
def t95150 : CertTree := (.conflictDup 3 5 9 11)
theorem t95150_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,6,0,9,10,2] [] [] t95150 = true := by
  decide +kernel
def t95149 : CertTree := (.conflictDup 4 7 7 9)
theorem t95149_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,6,10,9,0,2] [] [] t95149 = true := by
  decide +kernel
def t95148 : CertTree := (.conflictDup 0 3 5 7)
theorem t95148_ok : checkTreeNode 12 85 11 [1,3,10,7,5,8,6,0,9,0,2] [] [] t95148 = true := by
  decide +kernel
def t95147 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95147_ok : checkTreeNode 12 85 11 [1,3,0,7,5,8,6,0,9,0,2] [10] [] t95147 = true := by
  decide +kernel
def t95146 : CertTree := (.advance 0 3 t133507)
theorem t95146_ok : checkTreeNode 12 85 11 [1,3,7,0,5,0,6,9,8,0,2] [] [] t95146 = true := by
  dsimp only [t95146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133507_ok]
  decide +kernel
def t95145 : CertTree := (.advance 0 3 t133506)
theorem t95145_ok : checkTreeNode 12 85 11 [1,3,7,0,5,9,6,0,8,0,2] [] [] t95145 = true := by
  dsimp only [t95145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133506_ok]
  decide +kernel
def t95144 : CertTree := (.advance 0 3 t133505)
theorem t95144_ok : checkTreeNode 12 85 11 [1,3,7,0,5,0,6,8,9,0,2] [] [] t95144 = true := by
  dsimp only [t95144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133505_ok]
  decide +kernel
def t95143 : CertTree := (.advance 4 6 t133504)
theorem t95143_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,10,8,7,2] [] [] t95143 = true := by
  dsimp only [t95143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133504_ok]
  decide +kernel
def t95142 : CertTree := (.advance 4 6 t133503)
theorem t95142_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,10,0,8,7,2] [] [] t95142 = true := by
  dsimp only [t95142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133503_ok]
  decide +kernel
def t95141 : CertTree := (.conflictDup 3 5 8 10)
theorem t95141_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,0,0,8,7,2] [] [] t95141 = true := by
  decide +kernel
def t95140 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t95140_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,0,0,8,7,2] [] [] t95140 = true := by
  decide +kernel
def t95139 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t95139_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,0,8,7,2] [10] [] t95139 = true := by
  decide +kernel
def t95138 : CertTree := (.advance 4 6 t133502)
theorem t95138_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,8,10,7,2] [] [] t95138 = true := by
  dsimp only [t95138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133502_ok]
  decide +kernel
def t95137 : CertTree := (.advance 4 6 t133501)
theorem t95137_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,10,8,0,7,2] [] [] t95137 = true := by
  dsimp only [t95137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133501_ok]
  decide +kernel
def t95136 : CertTree := (.advance 4 6 t133500)
theorem t95136_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,0,8,0,7,2] [] [] t95136 = true := by
  dsimp only [t95136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133500_ok]
  decide +kernel
def t95135 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t95135_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,0,8,0,7,2] [] [] t95135 = true := by
  decide +kernel
def t95134 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95134_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,8,0,7,2] [10] [] t95134 = true := by
  decide +kernel
def t95133 : CertTree := (.conflictDup 4 7 8 11)
theorem t95133_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,8,0,10,7,2] [] [] t95133 = true := by
  decide +kernel
def t95132 : CertTree := (.advance 4 6 t133499)
theorem t95132_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,8,10,0,7,2] [] [] t95132 = true := by
  dsimp only [t95132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133499_ok]
  decide +kernel
def t95131 : CertTree := (.advance 4 6 t133498)
theorem t95131_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,8,0,0,7,2] [] [] t95131 = true := by
  dsimp only [t95131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133498_ok]
  decide +kernel
def t95130 : CertTree := (.conflictDup 0 3 5 7)
theorem t95130_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,8,0,0,7,2] [] [] t95130 = true := by
  decide +kernel
def t95129 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95129_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,8,0,0,7,2] [10] [] t95129 = true := by
  decide +kernel
def t95128 : CertTree := (.conflictDup 3 6 8 11)
theorem t95128_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,0,0,10,7,2] [] [] t95128 = true := by
  decide +kernel
def t95127 : CertTree := (.advance 4 6 t133497)
theorem t95127_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,0,10,0,7,2] [] [] t95127 = true := by
  dsimp only [t95127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133497_ok]
  decide +kernel
def t95126 : CertTree := (.advance 4 6 t133496)
theorem t95126_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,10,0,0,7,2] [] [] t95126 = true := by
  dsimp only [t95126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133496_ok]
  decide +kernel
def t95125 : CertTree := (.conflictDup 1 3 3 5)
theorem t95125_ok : checkTreeNode 12 85 11 [1,3,10,8,5,6,0,0,0,7,2] [] [] t95125 = true := by
  decide +kernel
def t95124 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95124_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,0,0,0,7,2] [10] [] t95124 = true := by
  decide +kernel
def t58077 : CertTree := (.advance 9 11 t95196)
theorem t58077_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,0,9,8,2] [] [] t58077 = true := by
  dsimp only [t58077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95196_ok]
  decide +kernel
def t58076 : CertTree := (.advance 9 11 t95195)
theorem t58076_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,9,0,8,2] [] [] t58076 = true := by
  dsimp only [t58076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95195_ok]
  decide +kernel
def t58075 : CertTree := (.advance 9 11 t95194)
theorem t58075_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,6,0,0,8,2] [] [] t58075 = true := by
  dsimp only [t58075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95194_ok]
  decide +kernel
def t58074 : CertTree := (.conflictDup 0 3 5 7)
theorem t58074_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,6,0,0,8,2] [] [] t58074 = true := by
  decide +kernel
def t58073 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t58073_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,0,0,8,2] [9] [] t58073 = true := by
  decide +kernel
def t58072 : CertTree := (.branch false t95190 [(2,t95191),(3,t95192),(7,t95193)])
theorem t58072_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,0,8,9,2] [] [] t58072 = true := by
  dsimp only [t58072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95190_ok,t95191_ok,t95192_ok,t95193_ok]
  decide +kernel
def t58071 : CertTree := (.branch false t95186 [(2,t95187),(3,t95188),(9,t95189)])
theorem t58071_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,9,8,0,2] [] [] t58071 = true := by
  dsimp only [t58071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95186_ok,t95187_ok,t95188_ok,t95189_ok]
  decide +kernel
def t58070 : CertTree := (.branch false t95182 [(2,t95183),(7,t95184),(9,t95185)])
theorem t58070_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,6,0,8,0,2] [] [] t58070 = true := by
  dsimp only [t58070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95182_ok,t95183_ok,t95184_ok,t95185_ok]
  decide +kernel
def t58069 : CertTree := (.conflictDup 0 3 5 7)
theorem t58069_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,6,0,8,0,2] [] [] t58069 = true := by
  decide +kernel
def t58068 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58068_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,0,8,0,2] [9] [] t58068 = true := by
  decide +kernel
def t58067 : CertTree := (.branch false t95178 [(2,t95179),(3,t95180),(8,t95181)])
theorem t58067_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,8,0,9,2] [] [] t58067 = true := by
  dsimp only [t58067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95178_ok,t95179_ok,t95180_ok,t95181_ok]
  decide +kernel
def t58066 : CertTree := (.dual 16 [(1,p 0x2e5a922d4816a38f34518828c2),(1,p 0xb96a48d1c318818c2),(1,p 0xb96a48b1c318818c2)] [])
theorem t58066_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,8,9,0,2] [] [] t58066 = true := by
  decide +kernel
def t58065 : CertTree := (.conflictDup 3 5 6 8)
theorem t58065_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,6,8,0,0,2] [] [] t58065 = true := by
  decide +kernel
def t58064 : CertTree := (.conflictDup 0 3 5 7)
theorem t58064_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,6,8,0,0,2] [] [] t58064 = true := by
  decide +kernel
def t58063 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58063_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,6,8,0,0,2] [9] [] t58063 = true := by
  decide +kernel
def t58062 : CertTree := (.advance 9 11 t95177)
theorem t58062_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,0,9,8,2] [] [] t58062 = true := by
  dsimp only [t58062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95177_ok]
  decide +kernel
def t58061 : CertTree := (.advance 9 11 t95176)
theorem t58061_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,9,0,8,2] [] [] t58061 = true := by
  dsimp only [t58061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95176_ok]
  decide +kernel
def t58060 : CertTree := (.advance 9 11 t95175)
theorem t58060_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,6,0,0,8,2] [] [] t58060 = true := by
  dsimp only [t58060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95175_ok]
  decide +kernel
def t58059 : CertTree := (.conflictDup 1 3 3 5)
theorem t58059_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,6,0,0,8,2] [] [] t58059 = true := by
  decide +kernel
def t58058 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t58058_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,0,0,8,2] [9] [] t58058 = true := by
  decide +kernel
def t58057 : CertTree := (.branch false t95171 [(2,t95172),(5,t95173),(7,t95174)])
theorem t58057_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,0,8,9,2] [] [] t58057 = true := by
  dsimp only [t58057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95171_ok,t95172_ok,t95173_ok,t95174_ok]
  decide +kernel
def t58056 : CertTree := (.branch false t95167 [(2,t95168),(5,t95169),(9,t95170)])
theorem t58056_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,9,8,0,2] [] [] t58056 = true := by
  dsimp only [t58056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95167_ok,t95168_ok,t95169_ok,t95170_ok]
  decide +kernel
def t58055 : CertTree := (.branch false t95163 [(2,t95164),(7,t95165),(9,t95166)])
theorem t58055_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,6,0,8,0,2] [] [] t58055 = true := by
  dsimp only [t58055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95163_ok,t95164_ok,t95165_ok,t95166_ok]
  decide +kernel
def t58054 : CertTree := (.conflictDup 1 3 3 5)
theorem t58054_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,6,0,8,0,2] [] [] t58054 = true := by
  decide +kernel
def t58053 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58053_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,0,8,0,2] [9] [] t58053 = true := by
  decide +kernel
def t58052 : CertTree := (.branch false t95159 [(2,t95160),(5,t95161),(8,t95162)])
theorem t58052_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,8,0,9,2] [] [] t58052 = true := by
  dsimp only [t58052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95159_ok,t95160_ok,t95161_ok,t95162_ok]
  decide +kernel
def t58051 : CertTree := (.branch false t95155 [(2,t95156),(5,t95157),(9,t95158)])
theorem t58051_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,8,9,0,2] [] [] t58051 = true := by
  dsimp only [t58051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95155_ok,t95156_ok,t95157_ok,t95158_ok]
  decide +kernel
def t58050 : CertTree := (.conflictDup 4 6 6 8)
theorem t58050_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,6,8,0,0,2] [] [] t58050 = true := by
  decide +kernel
def t58049 : CertTree := (.conflictDup 1 3 3 5)
theorem t58049_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,6,8,0,0,2] [] [] t58049 = true := by
  decide +kernel
def t58048 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t58048_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,6,8,0,0,2] [9] [] t58048 = true := by
  decide +kernel
def t58047 : CertTree := (.branch false t95151 [(2,t95152),(7,t95153),(8,t95154)])
theorem t58047_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,6,0,0,9,2] [] [] t58047 = true := by
  dsimp only [t58047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95151_ok,t95152_ok,t95153_ok,t95154_ok]
  decide +kernel
def t58046 : CertTree := (.branch false t95147 [(2,t95148),(7,t95149),(9,t95150)])
theorem t58046_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,6,0,9,0,2] [] [] t58046 = true := by
  dsimp only [t58046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95147_ok,t95148_ok,t95149_ok,t95150_ok]
  decide +kernel
def t58045 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t58045_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,6,9,0,0,2] [] [] t58045 = true := by
  decide +kernel
def t58044 : CertTree := (.conflictDup 1 4 4 7)
theorem t58044_ok : checkTreeNode 12 85 10 [1,3,9,7,5,8,6,0,0,0,2] [] [] t58044 = true := by
  decide +kernel
def t58043 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58043_ok : checkTreeNode 12 85 10 [1,3,0,7,5,8,6,0,0,0,2] [9] [] t58043 = true := by
  decide +kernel
def t58042 : CertTree := (.conflictDup 0 3 9 11)
theorem t58042_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,6,0,8,9,2] [] [] t58042 = true := by
  decide +kernel
def t58041 : CertTree := (.advance 1 3 t95146)
theorem t58041_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,6,9,8,0,2] [] [] t58041 = true := by
  dsimp only [t58041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95146_ok]
  decide +kernel
def t58040 : CertTree := (.advance 1 3 t95145)
theorem t58040_ok : checkTreeNode 12 85 10 [1,3,7,0,5,9,6,0,8,0,2] [] [] t58040 = true := by
  dsimp only [t58040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95145_ok]
  decide +kernel
def t58039 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t58039_ok : checkTreeNode 12 85 10 [1,3,7,9,5,0,6,0,8,0,2] [] [] t58039 = true := by
  decide +kernel
def t58038 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t58038_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,6,0,8,0,2] [9] [] t58038 = true := by
  decide +kernel
def t58037 : CertTree := (.conflictDup 0 3 9 11)
theorem t58037_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,6,8,0,9,2] [] [] t58037 = true := by
  decide +kernel
def t58036 : CertTree := (.advance 1 3 t95144)
theorem t58036_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,6,8,9,0,2] [] [] t58036 = true := by
  dsimp only [t58036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95144_ok]
  decide +kernel
def t58035 : CertTree := (.conflictDup 4 6 6 8)
theorem t58035_ok : checkTreeNode 12 85 10 [1,3,7,0,5,9,6,8,0,0,2] [] [] t58035 = true := by
  decide +kernel
def t58034 : CertTree := (.conflictDup 3 5 6 8)
theorem t58034_ok : checkTreeNode 12 85 10 [1,3,7,9,5,0,6,8,0,0,2] [] [] t58034 = true := by
  decide +kernel
def t58033 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t58033_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,6,8,0,0,2] [9] [] t58033 = true := by
  decide +kernel
def t58032 : CertTree := (.branch false t95139 [(2,t95140),(3,t95141),(6,t95142),(7,t95143)])
theorem t58032_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,0,8,7,2] [] [] t58032 = true := by
  dsimp only [t58032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95139_ok,t95140_ok,t95141_ok,t95142_ok,t95143_ok]
  decide +kernel
def t58031 : CertTree := (.branch false t95134 [(2,t95135),(3,t95136),(6,t95137),(8,t95138)])
theorem t58031_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,8,0,7,2] [] [] t58031 = true := by
  dsimp only [t58031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95134_ok,t95135_ok,t95136_ok,t95137_ok,t95138_ok]
  decide +kernel
def t58030 : CertTree := (.branch false t95129 [(2,t95130),(3,t95131),(7,t95132),(8,t95133)])
theorem t58030_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,8,0,0,7,2] [] [] t58030 = true := by
  dsimp only [t58030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95129_ok,t95130_ok,t95131_ok,t95132_ok,t95133_ok]
  decide +kernel
def t58029 : CertTree := (.branch false t95124 [(2,t95125),(6,t95126),(7,t95127),(8,t95128)])
theorem t58029_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,0,0,0,7,2] [] [] t58029 = true := by
  dsimp only [t58029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95124_ok,t95125_ok,t95126_ok,t95127_ok,t95128_ok]
  decide +kernel
def t30897 : CertTree := (.branch false t58073 [(2,t58074),(3,t58075),(7,t58076),(8,t58077)])
theorem t30897_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,6,0,0,8,2] [] [] t30897 = true := by
  dsimp only [t30897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58073_ok,t58074_ok,t58075_ok,t58076_ok,t58077_ok]
  decide +kernel
def t30896 : CertTree := (.branch false t58068 [(2,t58069),(3,t58070),(7,t58071),(9,t58072)])
theorem t30896_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,6,0,8,0,2] [] [] t30896 = true := by
  dsimp only [t30896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58068_ok,t58069_ok,t58070_ok,t58071_ok,t58072_ok]
  decide +kernel
def t30895 : CertTree := (.branch false t58063 [(2,t58064),(3,t58065),(8,t58066),(9,t58067)])
theorem t30895_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,6,8,0,0,2] [] [] t30895 = true := by
  dsimp only [t30895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58063_ok,t58064_ok,t58065_ok,t58066_ok,t58067_ok]
  decide +kernel
def t30894 : CertTree := (.conflictDup 3 5 5 7)
theorem t30894_ok : checkTreeNode 12 85 9 [1,3,0,8,5,7,6,0,0,0,2] [] [] t30894 = true := by
  decide +kernel
def t30893 : CertTree := (.conflictDup 0 3 4 6)
theorem t30893_ok : checkTreeNode 12 85 9 [1,3,8,0,5,7,6,0,0,0,2] [] [] t30893 = true := by
  decide +kernel
def t30892 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t30892_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,6,0,0,0,2] [8] [] t30892 = true := by
  decide +kernel
def t30891 : CertTree := (.branch false t58058 [(2,t58059),(5,t58060),(7,t58061),(8,t58062)])
theorem t30891_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,6,0,0,8,2] [] [] t30891 = true := by
  dsimp only [t30891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58058_ok,t58059_ok,t58060_ok,t58061_ok,t58062_ok]
  decide +kernel
def t30890 : CertTree := (.branch false t58053 [(2,t58054),(5,t58055),(7,t58056),(9,t58057)])
theorem t30890_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,6,0,8,0,2] [] [] t30890 = true := by
  dsimp only [t30890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58053_ok,t58054_ok,t58055_ok,t58056_ok,t58057_ok]
  decide +kernel
def t30889 : CertTree := (.branch false t58048 [(2,t58049),(5,t58050),(8,t58051),(9,t58052)])
theorem t30889_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,6,8,0,0,2] [] [] t30889 = true := by
  dsimp only [t30889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58048_ok,t58049_ok,t58050_ok,t58051_ok,t58052_ok]
  decide +kernel
def t30888 : CertTree := (.branch false t58043 [(2,t58044),(7,t58045),(8,t58046),(9,t58047)])
theorem t30888_ok : checkTreeNode 12 85 9 [1,3,0,7,5,8,6,0,0,0,2] [] [] t30888 = true := by
  dsimp only [t30888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58043_ok,t58044_ok,t58045_ok,t58046_ok,t58047_ok]
  decide +kernel
def t30887 : CertTree := (.conflictDup 0 3 3 5)
theorem t30887_ok : checkTreeNode 12 85 9 [1,3,8,7,5,0,6,0,0,0,2] [] [] t30887 = true := by
  decide +kernel
def t30886 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t30886_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,6,0,0,0,2] [8] [] t30886 = true := by
  decide +kernel
def t30885 : CertTree := (.conflictDup 1 3 9 11)
theorem t30885_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,6,0,0,8,2] [] [] t30885 = true := by
  decide +kernel
def t30884 : CertTree := (.branch false t58038 [(3,t58039),(5,t58040),(7,t58041),(9,t58042)])
theorem t30884_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,6,0,8,0,2] [] [] t30884 = true := by
  dsimp only [t30884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58038_ok,t58039_ok,t58040_ok,t58041_ok,t58042_ok]
  decide +kernel
def t30883 : CertTree := (.branch false t58033 [(3,t58034),(5,t58035),(8,t58036),(9,t58037)])
theorem t30883_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,6,8,0,0,2] [] [] t30883 = true := by
  dsimp only [t30883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58033_ok,t58034_ok,t58035_ok,t58036_ok,t58037_ok]
  decide +kernel
def t30882 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(3461,p 0x174c84202108),(1539,p 0x264210)] [])
theorem t30882_ok : checkTreeNode 12 85 9 [1,3,7,0,5,8,6,0,0,0,2] [] [] t30882 = true := by
  decide +kernel
def t30881 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t30881_ok : checkTreeNode 12 85 9 [1,3,7,8,5,0,6,0,0,0,2] [] [] t30881 = true := by
  decide +kernel
def t30880 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t30880_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,6,0,0,0,2] [8] [] t30880 = true := by
  decide +kernel
def t30879 : CertTree := (.advance 9 11 t58032)
theorem t30879_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,0,8,7,2] [] [] t30879 = true := by
  dsimp only [t30879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58032_ok]
  decide +kernel
def t30878 : CertTree := (.advance 9 11 t58031)
theorem t30878_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,8,0,7,2] [] [] t30878 = true := by
  dsimp only [t30878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58031_ok]
  decide +kernel
def t30877 : CertTree := (.advance 9 11 t58030)
theorem t30877_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,8,0,0,7,2] [] [] t30877 = true := by
  dsimp only [t30877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58030_ok]
  decide +kernel
def t30876 : CertTree := (.advance 9 11 t58029)
theorem t30876_ok : checkTreeNode 12 85 9 [1,3,0,8,5,6,0,0,0,7,2] [] [] t30876 = true := by
  dsimp only [t30876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58029_ok]
  decide +kernel
def t30875 : CertTree := (.conflictDup 1 3 4 6)
theorem t30875_ok : checkTreeNode 12 85 9 [1,3,8,0,5,6,0,0,0,7,2] [] [] t30875 = true := by
  decide +kernel
def t30874 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t30874_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,0,0,7,2] [8] [] t30874 = true := by
  decide +kernel
def t15501 : CertTree := (.branch false t30892 [(2,t30893),(3,t30894),(7,t30895),(8,t30896),(9,t30897)])
theorem t15501_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,6,0,0,0,2] [] [] t15501 = true := by
  dsimp only [t15501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30892_ok,t30893_ok,t30894_ok,t30895_ok,t30896_ok,t30897_ok]
  decide +kernel
def t15500 : CertTree := (.branch false t30886 [(2,t30887),(5,t30888),(7,t30889),(8,t30890),(9,t30891)])
theorem t15500_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,6,0,0,0,2] [] [] t15500 = true := by
  dsimp only [t15500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30886_ok,t30887_ok,t30888_ok,t30889_ok,t30890_ok,t30891_ok]
  decide +kernel
def t15499 : CertTree := (.branch false t30880 [(3,t30881),(5,t30882),(7,t30883),(8,t30884),(9,t30885)])
theorem t15499_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,6,0,0,0,2] [] [] t15499 = true := by
  dsimp only [t15499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30880_ok,t30881_ok,t30882_ok,t30883_ok,t30884_ok,t30885_ok]
  decide +kernel
def t15498 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t15498_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,0,0,0,2] [7] [] t15498 = true := by
  decide +kernel
def t15497 : CertTree := (.branch false t30874 [(2,t30875),(3,t30876),(6,t30877),(7,t30878),(8,t30879)])
theorem t15497_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,0,0,7,2] [] [] t15497 = true := by
  dsimp only [t15497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30874_ok,t30875_ok,t30876_ok,t30877_ok,t30878_ok,t30879_ok]
  decide +kernel
end Pure12L85
