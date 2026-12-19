import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209954 : CertTree := (.conflictDup 2 4 7 10)
theorem t209954_ok : checkTreeNode 12 85 16 [2,1,15,9,5,8,12,7,11,6,4] [] [] t209954 = true := by
  decide +kernel
def t209953 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209953_ok : checkTreeNode 12 85 16 [2,1,0,9,5,8,12,7,11,6,4] [15] [] t209953 = true := by
  decide +kernel
def t207093 : CertTree := (.conflictDup 3 6 7 9)
theorem t207093_ok : checkTreeNode 12 85 15 [2,1,0,11,7,5,8,14,9,6,4] [] [] t207093 = true := by
  decide +kernel
def t207092 : CertTree := (.conflictDup 1 3 8 10)
theorem t207092_ok : checkTreeNode 12 85 15 [2,1,14,11,7,5,8,0,9,6,4] [] [] t207092 = true := by
  decide +kernel
def t207091 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207091_ok : checkTreeNode 12 85 15 [2,1,0,11,7,5,8,0,9,6,4] [14] [] t207091 = true := by
  decide +kernel
def t207090 : CertTree := (.conflictDup 4 7 8 10)
theorem t207090_ok : checkTreeNode 12 85 15 [2,1,0,11,7,5,8,9,14,6,4] [] [] t207090 = true := by
  decide +kernel
def t207089 : CertTree := (.conflictDup 0 3 6 8)
theorem t207089_ok : checkTreeNode 12 85 15 [2,1,14,11,7,5,8,9,0,6,4] [] [] t207089 = true := by
  decide +kernel
def t207088 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207088_ok : checkTreeNode 12 85 15 [2,1,0,11,7,5,8,9,0,6,4] [14] [] t207088 = true := by
  decide +kernel
def t207087 : CertTree := (.conflictDup 5 8 8 11)
theorem t207087_ok : checkTreeNode 12 85 15 [2,1,0,9,7,5,8,11,14,6,4] [] [] t207087 = true := by
  decide +kernel
def t207086 : CertTree := (.conflictDup 1 4 5 8)
theorem t207086_ok : checkTreeNode 12 85 15 [2,1,14,9,7,5,8,11,0,6,4] [] [] t207086 = true := by
  decide +kernel
def t207085 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207085_ok : checkTreeNode 12 85 15 [2,1,0,9,7,5,8,11,0,6,4] [14] [] t207085 = true := by
  decide +kernel
def t207083 : CertTree := (.branch false t209953 [(2,t209954)])
theorem t207083_ok : checkTreeNode 12 85 15 [2,1,0,9,5,8,12,7,11,6,4] [] [] t207083 = true := by
  dsimp only [t207083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209953_ok,t209954_ok]
  decide +kernel
def t207082 : CertTree := (.conflictDup 1 3 8 10)
theorem t207082_ok : checkTreeNode 12 85 15 [2,1,14,8,5,12,11,7,9,6,4] [] [] t207082 = true := by
  decide +kernel
def t207081 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207081_ok : checkTreeNode 12 85 15 [2,1,0,8,5,12,11,7,9,6,4] [14] [] t207081 = true := by
  decide +kernel
def t198808 : CertTree := (.conflictDup 5 7 8 11)
theorem t198808_ok : checkTreeNode 12 85 14 [2,1,0,9,7,5,13,11,8,6,4] [] [] t198808 = true := by
  decide +kernel
def t198807 : CertTree := (.conflictDup 1 3 8 10)
theorem t198807_ok : checkTreeNode 12 85 14 [2,1,13,9,7,5,0,11,8,6,4] [] [] t198807 = true := by
  decide +kernel
def t198806 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198806_ok : checkTreeNode 12 85 14 [2,1,0,9,7,5,0,11,8,6,4] [13] [] t198806 = true := by
  decide +kernel
def t198805 : CertTree := (.conflictDup 3 6 8 11)
theorem t198805_ok : checkTreeNode 12 85 14 [2,1,0,11,7,5,9,8,13,6,4] [] [] t198805 = true := by
  decide +kernel
def t198804 : CertTree := (.conflictDup 1 3 5 7)
theorem t198804_ok : checkTreeNode 12 85 14 [2,1,13,11,7,5,9,8,0,6,4] [] [] t198804 = true := by
  decide +kernel
def t198803 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198803_ok : checkTreeNode 12 85 14 [2,1,0,11,7,5,9,8,0,6,4] [13] [] t198803 = true := by
  decide +kernel
def t198802 : CertTree := (.branch false t207091 [(2,t207092),(7,t207093)])
theorem t198802_ok : checkTreeNode 12 85 14 [2,1,0,11,7,5,8,0,9,6,4] [] [] t198802 = true := by
  dsimp only [t198802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207091_ok,t207092_ok,t207093_ok]
  decide +kernel
def t198801 : CertTree := (.branch false t207088 [(2,t207089),(8,t207090)])
theorem t198801_ok : checkTreeNode 12 85 14 [2,1,0,11,7,5,8,9,0,6,4] [] [] t198801 = true := by
  dsimp only [t198801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207088_ok,t207089_ok,t207090_ok]
  decide +kernel
def t198800 : CertTree := (.branch false t207085 [(2,t207086),(8,t207087)])
theorem t198800_ok : checkTreeNode 12 85 14 [2,1,0,9,7,5,8,11,0,6,4] [] [] t198800 = true := by
  dsimp only [t198800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207085_ok,t207086_ok,t207087_ok]
  decide +kernel
def t198793 : CertTree := (.advance 3 5 t207083)
theorem t198793_ok : checkTreeNode 12 85 14 [2,1,0,9,5,8,12,7,11,6,4] [] [] t198793 = true := by
  dsimp only [t198793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207083_ok]
  decide +kernel
def t198792 : CertTree := (.branch false t207081 [(2,t207082)])
theorem t198792_ok : checkTreeNode 12 85 14 [2,1,0,8,5,12,11,7,9,6,4] [] [] t198792 = true := by
  dsimp only [t198792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207081_ok,t207082_ok]
  decide +kernel
def t180405 : CertTree := (.branch false t198806 [(2,t198807),(6,t198808)])
theorem t180405_ok : checkTreeNode 12 85 13 [2,1,0,9,7,5,0,11,8,6,4] [] [] t180405 = true := by
  dsimp only [t180405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198806_ok,t198807_ok,t198808_ok]
  decide +kernel
def t180404 : CertTree := (.branch false t198803 [(2,t198804),(8,t198805)])
theorem t180404_ok : checkTreeNode 12 85 13 [2,1,0,11,7,5,9,8,0,6,4] [] [] t180404 = true := by
  dsimp only [t180404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198803_ok,t198804_ok,t198805_ok]
  decide +kernel
def t180403 : CertTree := (.advance 5 7 t198802)
theorem t180403_ok : checkTreeNode 12 85 13 [2,1,0,11,7,5,8,0,9,6,4] [] [] t180403 = true := by
  dsimp only [t180403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198802_ok]
  decide +kernel
def t180402 : CertTree := (.advance 5 7 t198801)
theorem t180402_ok : checkTreeNode 12 85 13 [2,1,0,11,7,5,8,9,0,6,4] [] [] t180402 = true := by
  dsimp only [t180402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198801_ok]
  decide +kernel
def t180401 : CertTree := (.advance 5 7 t198800)
theorem t180401_ok : checkTreeNode 12 85 13 [2,1,0,9,7,5,8,11,0,6,4] [] [] t180401 = true := by
  dsimp only [t180401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198800_ok]
  decide +kernel
def t180400 : CertTree := (.conflictDup 4 6 7 9)
theorem t180400_ok : checkTreeNode 12 85 13 [2,1,0,7,12,5,11,9,8,6,4] [] [] t180400 = true := by
  decide +kernel
def t180399 : CertTree := (.conflictDup 1 4 6 8)
theorem t180399_ok : checkTreeNode 12 85 13 [2,1,12,7,0,5,11,9,8,6,4] [] [] t180399 = true := by
  decide +kernel
def t180398 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180398_ok : checkTreeNode 12 85 13 [2,1,0,7,0,5,11,9,8,6,4] [12] [] t180398 = true := by
  decide +kernel
def t180397 : CertTree := (.conflictDup 5 8 8 11)
theorem t180397_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,9,8,12,6,4] [] [] t180397 = true := by
  decide +kernel
def t180396 : CertTree := (.conflictDup 0 4 5 8)
theorem t180396_ok : checkTreeNode 12 85 13 [2,1,12,7,11,5,9,8,0,6,4] [] [] t180396 = true := by
  decide +kernel
def t180395 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180395_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,9,8,0,6,4] [12] [] t180395 = true := by
  decide +kernel
def t180394 : CertTree := (.conflictDup 3 7 7 11)
theorem t180394_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,8,12,9,6,4] [] [] t180394 = true := by
  decide +kernel
def t180393 : CertTree := (.conflictDup 2 4 8 11)
theorem t180393_ok : checkTreeNode 12 85 13 [2,1,12,7,11,5,8,0,9,6,4] [] [] t180393 = true := by
  decide +kernel
def t180392 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180392_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,8,0,9,6,4] [12] [] t180392 = true := by
  decide +kernel
def t180391 : CertTree := (.conflictDup 5 8 8 11)
theorem t180391_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,8,9,12,6,4] [] [] t180391 = true := by
  decide +kernel
def t180390 : CertTree := (.conflictDup 0 4 5 8)
theorem t180390_ok : checkTreeNode 12 85 13 [2,1,12,7,11,5,8,9,0,6,4] [] [] t180390 = true := by
  decide +kernel
def t180389 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180389_ok : checkTreeNode 12 85 13 [2,1,0,7,11,5,8,9,0,6,4] [12] [] t180389 = true := by
  decide +kernel
def t180388 : CertTree := (.conflictDup 4 7 8 11)
theorem t180388_ok : checkTreeNode 12 85 13 [2,1,0,7,9,5,8,11,12,6,4] [] [] t180388 = true := by
  decide +kernel
def t180387 : CertTree := (.conflictDup 2 4 6 8)
theorem t180387_ok : checkTreeNode 12 85 13 [2,1,12,7,9,5,8,11,0,6,4] [] [] t180387 = true := by
  decide +kernel
def t180386 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180386_ok : checkTreeNode 12 85 13 [2,1,0,7,9,5,8,11,0,6,4] [12] [] t180386 = true := by
  decide +kernel
def t180385 : CertTree := (.conflictDup 6 8 8 11)
theorem t180385_ok : checkTreeNode 12 85 13 [2,1,0,7,8,5,9,12,11,6,4] [] [] t180385 = true := by
  decide +kernel
def t180384 : CertTree := (.conflictDup 0 4 4 7)
theorem t180384_ok : checkTreeNode 12 85 13 [2,1,12,7,8,5,9,0,11,6,4] [] [] t180384 = true := by
  decide +kernel
def t180383 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180383_ok : checkTreeNode 12 85 13 [2,1,0,7,8,5,9,0,11,6,4] [12] [] t180383 = true := by
  decide +kernel
def t180336 : CertTree := (.conflictDup 4 6 8 11)
theorem t180336_ok : checkTreeNode 12 85 13 [2,1,0,9,5,12,11,8,7,6,4] [] [] t180336 = true := by
  decide +kernel
def t180335 : CertTree := (.conflictDup 1 3 8 10)
theorem t180335_ok : checkTreeNode 12 85 13 [2,1,12,9,5,0,11,8,7,6,4] [] [] t180335 = true := by
  decide +kernel
def t180334 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180334_ok : checkTreeNode 12 85 13 [2,1,0,9,5,0,11,8,7,6,4] [12] [] t180334 = true := by
  decide +kernel
def t180333 : CertTree := (.conflictDup 4 6 8 11)
theorem t180333_ok : checkTreeNode 12 85 13 [2,1,0,9,5,12,8,11,7,6,4] [] [] t180333 = true := by
  decide +kernel
def t180332 : CertTree := (.conflictDup 1 3 8 10)
theorem t180332_ok : checkTreeNode 12 85 13 [2,1,12,9,5,0,8,11,7,6,4] [] [] t180332 = true := by
  decide +kernel
def t180331 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180331_ok : checkTreeNode 12 85 13 [2,1,0,9,5,0,8,11,7,6,4] [12] [] t180331 = true := by
  decide +kernel
def t180330 : CertTree := (.conflictDup 3 6 7 10)
theorem t180330_ok : checkTreeNode 12 85 13 [2,1,0,9,5,11,8,12,7,6,4] [] [] t180330 = true := by
  decide +kernel
def t180329 : CertTree := (.conflictDup 1 3 8 10)
theorem t180329_ok : checkTreeNode 12 85 13 [2,1,12,9,5,11,8,0,7,6,4] [] [] t180329 = true := by
  decide +kernel
def t180328 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180328_ok : checkTreeNode 12 85 13 [2,1,0,9,5,11,8,0,7,6,4] [12] [] t180328 = true := by
  decide +kernel
def t180327 : CertTree := (.conflictDup 4 7 8 11)
theorem t180327_ok : checkTreeNode 12 85 13 [2,1,0,11,5,9,8,7,12,6,4] [] [] t180327 = true := by
  decide +kernel
def t180326 : CertTree := (.conflictDup 0 3 6 8)
theorem t180326_ok : checkTreeNode 12 85 13 [2,1,12,11,5,9,8,7,0,6,4] [] [] t180326 = true := by
  decide +kernel
def t180325 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180325_ok : checkTreeNode 12 85 13 [2,1,0,11,5,9,8,7,0,6,4] [12] [] t180325 = true := by
  decide +kernel
def t180324 : CertTree := (.conflictDup 4 6 8 10)
theorem t180324_ok : checkTreeNode 12 85 13 [2,1,0,9,5,12,8,7,11,6,4] [] [] t180324 = true := by
  decide +kernel
def t180323 : CertTree := (.conflictDup 2 4 8 11)
theorem t180323_ok : checkTreeNode 12 85 13 [2,1,12,9,5,0,8,7,11,6,4] [] [] t180323 = true := by
  decide +kernel
def t180322 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180322_ok : checkTreeNode 12 85 13 [2,1,0,9,5,0,8,7,11,6,4] [12] [] t180322 = true := by
  decide +kernel
def t180321 : CertTree := (.conflictDup 3 6 7 10)
theorem t180321_ok : checkTreeNode 12 85 13 [2,1,0,9,5,11,8,7,12,6,4] [] [] t180321 = true := by
  decide +kernel
def t180320 : CertTree := (.conflictDup 0 3 6 8)
theorem t180320_ok : checkTreeNode 12 85 13 [2,1,12,9,5,11,8,7,0,6,4] [] [] t180320 = true := by
  decide +kernel
def t180319 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180319_ok : checkTreeNode 12 85 13 [2,1,0,9,5,11,8,7,0,6,4] [12] [] t180319 = true := by
  decide +kernel
def t180318 : CertTree := (.advance 4 6 t198793)
theorem t180318_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,12,7,11,6,4] [] [] t180318 = true := by
  dsimp only [t180318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198793_ok]
  decide +kernel
def t180317 : CertTree := (.conflictDup 2 4 8 11)
theorem t180317_ok : checkTreeNode 12 85 13 [2,1,12,9,5,8,0,7,11,6,4] [] [] t180317 = true := by
  decide +kernel
def t180316 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180316_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,0,7,11,6,4] [12] [] t180316 = true := by
  decide +kernel
def t180315 : CertTree := (.conflictDup 3 6 8 11)
theorem t180315_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,11,7,12,6,4] [] [] t180315 = true := by
  decide +kernel
def t180314 : CertTree := (.conflictDup 2 5 5 8)
theorem t180314_ok : checkTreeNode 12 85 13 [2,1,12,9,5,8,11,7,0,6,4] [] [] t180314 = true := by
  decide +kernel
def t180313 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180313_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,11,7,0,6,4] [12] [] t180313 = true := by
  decide +kernel
def t180312 : CertTree := (.advance 3 5 t198792)
theorem t180312_ok : checkTreeNode 12 85 13 [2,1,0,8,5,12,11,7,9,6,4] [] [] t180312 = true := by
  dsimp only [t180312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198792_ok]
  decide +kernel
def t180311 : CertTree := (.conflictDup 0 3 8 10)
theorem t180311_ok : checkTreeNode 12 85 13 [2,1,12,8,5,0,11,7,9,6,4] [] [] t180311 = true := by
  decide +kernel
def t180310 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180310_ok : checkTreeNode 12 85 13 [2,1,0,8,5,0,11,7,9,6,4] [12] [] t180310 = true := by
  decide +kernel
def t180309 : CertTree := (.conflictDup 5 7 8 11)
theorem t180309_ok : checkTreeNode 12 85 13 [2,1,0,8,5,12,9,7,11,6,4] [] [] t180309 = true := by
  decide +kernel
def t180308 : CertTree := (.conflictDup 1 4 8 11)
theorem t180308_ok : checkTreeNode 12 85 13 [2,1,12,8,5,0,9,7,11,6,4] [] [] t180308 = true := by
  decide +kernel
def t180307 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180307_ok : checkTreeNode 12 85 13 [2,1,0,8,5,0,9,7,11,6,4] [12] [] t180307 = true := by
  decide +kernel
def t180306 : CertTree := (.conflictDup 5 7 8 11)
theorem t180306_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,12,7,11,6,4] [] [] t180306 = true := by
  decide +kernel
def t180305 : CertTree := (.conflictDup 1 4 8 11)
theorem t180305_ok : checkTreeNode 12 85 13 [2,1,12,8,5,9,0,7,11,6,4] [] [] t180305 = true := by
  decide +kernel
def t180304 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180304_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,0,7,11,6,4] [12] [] t180304 = true := by
  decide +kernel
def t180303 : CertTree := (.conflictDup 3 6 8 11)
theorem t180303_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,11,7,12,6,4] [] [] t180303 = true := by
  decide +kernel
def t180302 : CertTree := (.conflictDup 2 4 5 7)
theorem t180302_ok : checkTreeNode 12 85 13 [2,1,12,8,5,9,11,7,0,6,4] [] [] t180302 = true := by
  decide +kernel
def t180301 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180301_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,11,7,0,6,4] [12] [] t180301 = true := by
  decide +kernel
def t148811 : CertTree := (.conflictDup 4 7 7 10)
theorem t148811_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,11,9,8,6,4] [] [] t148811 = true := by
  decide +kernel
def t148810 : CertTree := (.conflictDup 3 5 8 11)
theorem t148810_ok : checkTreeNode 12 85 12 [2,1,0,11,7,5,0,9,8,6,4] [] [] t148810 = true := by
  decide +kernel
def t148809 : CertTree := (.conflictDup 0 3 8 10)
theorem t148809_ok : checkTreeNode 12 85 12 [2,1,11,0,7,5,0,9,8,6,4] [] [] t148809 = true := by
  decide +kernel
def t148808 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148808_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,0,9,8,6,4] [11] [] t148808 = true := by
  decide +kernel
def t148807 : CertTree := (.advance 4 6 t180405)
theorem t148807_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,0,11,8,6,4] [] [] t148807 = true := by
  dsimp only [t148807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180405_ok]
  decide +kernel
def t148806 : CertTree := (.conflictDup 3 5 5 7)
theorem t148806_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,11,0,8,6,4] [] [] t148806 = true := by
  decide +kernel
def t148805 : CertTree := (.conflictDup 0 3 8 10)
theorem t148805_ok : checkTreeNode 12 85 12 [2,1,11,9,7,5,0,0,8,6,4] [] [] t148805 = true := by
  decide +kernel
def t148804 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t148804_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,0,0,8,6,4] [11] [] t148804 = true := by
  decide +kernel
def t148803 : CertTree := (.conflictDup 6 8 8 11)
theorem t148803_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,11,8,9,6,4] [] [] t148803 = true := by
  decide +kernel
def t148802 : CertTree := (.conflictDup 3 6 7 10)
theorem t148802_ok : checkTreeNode 12 85 12 [2,1,0,11,7,5,0,8,9,6,4] [] [] t148802 = true := by
  decide +kernel
def t148801 : CertTree := (.conflictDup 1 3 4 6)
theorem t148801_ok : checkTreeNode 12 85 12 [2,1,11,0,7,5,0,8,9,6,4] [] [] t148801 = true := by
  decide +kernel
def t148800 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148800_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,0,8,9,6,4] [11] [] t148800 = true := by
  decide +kernel
def t148799 : CertTree := (.conflictDup 4 7 8 11)
theorem t148799_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,9,8,11,6,4] [] [] t148799 = true := by
  decide +kernel
def t148798 : CertTree := (.advance 4 6 t180404)
theorem t148798_ok : checkTreeNode 12 85 12 [2,1,0,11,7,5,9,8,0,6,4] [] [] t148798 = true := by
  dsimp only [t148798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180404_ok]
  decide +kernel
def t148797 : CertTree := (.conflictDup 0 3 5 7)
theorem t148797_ok : checkTreeNode 12 85 12 [2,1,11,0,7,5,9,8,0,6,4] [] [] t148797 = true := by
  decide +kernel
def t148796 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148796_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,9,8,0,6,4] [11] [] t148796 = true := by
  decide +kernel
def t148795 : CertTree := (.conflictDup 3 6 8 11)
theorem t148795_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,0,8,11,6,4] [] [] t148795 = true := by
  decide +kernel
def t148794 : CertTree := (.conflictDup 3 5 5 7)
theorem t148794_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,11,8,0,6,4] [] [] t148794 = true := by
  decide +kernel
def t148793 : CertTree := (.conflictDup 1 3 4 6)
theorem t148793_ok : checkTreeNode 12 85 12 [2,1,11,9,7,5,0,8,0,6,4] [] [] t148793 = true := by
  decide +kernel
def t148792 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148792_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,0,8,0,6,4] [11] [] t148792 = true := by
  decide +kernel
def t148791 : CertTree := (.conflictDup 6 8 8 11)
theorem t148791_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,8,11,9,6,4] [] [] t148791 = true := by
  decide +kernel
def t148790 : CertTree := (.advance 4 6 t180403)
theorem t148790_ok : checkTreeNode 12 85 12 [2,1,0,11,7,5,8,0,9,6,4] [] [] t148790 = true := by
  dsimp only [t148790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180403_ok]
  decide +kernel
def t148789 : CertTree := (.conflictDup 1 3 4 6)
theorem t148789_ok : checkTreeNode 12 85 12 [2,1,11,0,7,5,8,0,9,6,4] [] [] t148789 = true := by
  decide +kernel
def t148788 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t148788_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,8,0,9,6,4] [11] [] t148788 = true := by
  decide +kernel
def t148787 : CertTree := (.conflictDup 6 8 8 10)
theorem t148787_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,8,9,11,6,4] [] [] t148787 = true := by
  decide +kernel
def t148786 : CertTree := (.advance 4 6 t180402)
theorem t148786_ok : checkTreeNode 12 85 12 [2,1,0,11,7,5,8,9,0,6,4] [] [] t148786 = true := by
  dsimp only [t148786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180402_ok]
  decide +kernel
def t148785 : CertTree := (.conflictDup 1 3 4 6)
theorem t148785_ok : checkTreeNode 12 85 12 [2,1,11,0,7,5,8,9,0,6,4] [] [] t148785 = true := by
  decide +kernel
def t148784 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148784_ok : checkTreeNode 12 85 12 [2,1,0,0,7,5,8,9,0,6,4] [11] [] t148784 = true := by
  decide +kernel
def t148783 : CertTree := (.conflictDup 3 6 8 11)
theorem t148783_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,8,0,11,6,4] [] [] t148783 = true := by
  decide +kernel
def t148782 : CertTree := (.advance 4 6 t180401)
theorem t148782_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,8,11,0,6,4] [] [] t148782 = true := by
  dsimp only [t148782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180401_ok]
  decide +kernel
def t148781 : CertTree := (.conflictDup 2 4 4 7)
theorem t148781_ok : checkTreeNode 12 85 12 [2,1,11,9,7,5,8,0,0,6,4] [] [] t148781 = true := by
  decide +kernel
def t148780 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148780_ok : checkTreeNode 12 85 12 [2,1,0,9,7,5,8,0,0,6,4] [11] [] t148780 = true := by
  decide +kernel
def t148779 : CertTree := (.conflictDup 3 6 7 9)
theorem t148779_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,0,9,11,6,4] [] [] t148779 = true := by
  decide +kernel
def t148778 : CertTree := (.conflictDup 3 6 6 8)
theorem t148778_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,11,9,0,6,4] [] [] t148778 = true := by
  decide +kernel
def t148777 : CertTree := (.conflictDup 1 3 4 6)
theorem t148777_ok : checkTreeNode 12 85 12 [2,1,11,8,7,5,0,9,0,6,4] [] [] t148777 = true := by
  decide +kernel
def t148776 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148776_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,0,9,0,6,4] [11] [] t148776 = true := by
  decide +kernel
def t148775 : CertTree := (.conflictDup 4 7 8 11)
theorem t148775_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,9,0,11,6,4] [] [] t148775 = true := by
  decide +kernel
def t148774 : CertTree := (.conflictDup 3 6 6 8)
theorem t148774_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,9,11,0,6,4] [] [] t148774 = true := by
  decide +kernel
def t148773 : CertTree := (.conflictDup 0 3 5 7)
theorem t148773_ok : checkTreeNode 12 85 12 [2,1,11,8,7,5,9,0,0,6,4] [] [] t148773 = true := by
  decide +kernel
def t148772 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148772_ok : checkTreeNode 12 85 12 [2,1,0,8,7,5,9,0,0,6,4] [11] [] t148772 = true := by
  decide +kernel
def t148771 : CertTree := (.branch false t180398 [(2,t180399),(4,t180400)])
theorem t148771_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,11,9,8,6,4] [] [] t148771 = true := by
  dsimp only [t148771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180398_ok,t180399_ok,t180400_ok]
  decide +kernel
def t148770 : CertTree := (.conflictDup 3 5 8 11)
theorem t148770_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,0,9,8,6,4] [] [] t148770 = true := by
  decide +kernel
def t148769 : CertTree := (.conflictDup 2 4 8 11)
theorem t148769_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,0,9,8,6,4] [] [] t148769 = true := by
  decide +kernel
def t148768 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148768_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,0,9,8,6,4] [11] [] t148768 = true := by
  decide +kernel
def t148767 : CertTree := (.conflictDup 6 8 8 11)
theorem t148767_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,11,8,9,6,4] [] [] t148767 = true := by
  decide +kernel
def t148766 : CertTree := (.conflictDup 3 6 7 10)
theorem t148766_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,0,8,9,6,4] [] [] t148766 = true := by
  decide +kernel
def t148765 : CertTree := (.conflictDup 1 4 8 11)
theorem t148765_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,0,8,9,6,4] [] [] t148765 = true := by
  decide +kernel
def t148764 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148764_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,0,8,9,6,4] [11] [] t148764 = true := by
  decide +kernel
def t148763 : CertTree := (.conflictDup 6 8 8 10)
theorem t148763_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,9,8,11,6,4] [] [] t148763 = true := by
  decide +kernel
def t148762 : CertTree := (.branch false t180395 [(2,t180396),(8,t180397)])
theorem t148762_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,9,8,0,6,4] [] [] t148762 = true := by
  dsimp only [t148762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180395_ok,t180396_ok,t180397_ok]
  decide +kernel
def t148761 : CertTree := (.conflictDup 0 3 5 7)
theorem t148761_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,9,8,0,6,4] [] [] t148761 = true := by
  decide +kernel
def t148760 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148760_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,9,8,0,6,4] [11] [] t148760 = true := by
  decide +kernel
def t148759 : CertTree := (.conflictDup 3 6 8 11)
theorem t148759_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,0,8,11,6,4] [] [] t148759 = true := by
  decide +kernel
def t148758 : CertTree := (.conflictDup 3 5 5 7)
theorem t148758_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,11,8,0,6,4] [] [] t148758 = true := by
  decide +kernel
def t148757 : CertTree := (.conflictDup 0 3 4 6)
theorem t148757_ok : checkTreeNode 12 85 12 [2,1,11,7,9,5,0,8,0,6,4] [] [] t148757 = true := by
  decide +kernel
def t148756 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148756_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,0,8,0,6,4] [11] [] t148756 = true := by
  decide +kernel
def t148755 : CertTree := (.conflictDup 6 8 8 11)
theorem t148755_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,8,11,9,6,4] [] [] t148755 = true := by
  decide +kernel
def t148754 : CertTree := (.branch false t180392 [(2,t180393),(7,t180394)])
theorem t148754_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,8,0,9,6,4] [] [] t148754 = true := by
  dsimp only [t148754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180392_ok,t180393_ok,t180394_ok]
  decide +kernel
def t148753 : CertTree := (.conflictDup 1 4 8 11)
theorem t148753_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,8,0,9,6,4] [] [] t148753 = true := by
  decide +kernel
def t148752 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148752_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,8,0,9,6,4] [11] [] t148752 = true := by
  decide +kernel
def t148751 : CertTree := (.conflictDup 6 8 8 10)
theorem t148751_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,8,9,11,6,4] [] [] t148751 = true := by
  decide +kernel
def t148750 : CertTree := (.branch false t180389 [(2,t180390),(8,t180391)])
theorem t148750_ok : checkTreeNode 12 85 12 [2,1,0,7,11,5,8,9,0,6,4] [] [] t148750 = true := by
  dsimp only [t148750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180389_ok,t180390_ok,t180391_ok]
  decide +kernel
def t148749 : CertTree := (.dual 4 [(1,p 0x1725281a3148)] [])
theorem t148749_ok : checkTreeNode 12 85 12 [2,1,11,7,0,5,8,9,0,6,4] [] [] t148749 = true := by
  decide +kernel
def t148748 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148748_ok : checkTreeNode 12 85 12 [2,1,0,7,0,5,8,9,0,6,4] [11] [] t148748 = true := by
  decide +kernel
def t148747 : CertTree := (.conflictDup 3 6 8 11)
theorem t148747_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,8,0,11,6,4] [] [] t148747 = true := by
  decide +kernel
def t148746 : CertTree := (.branch false t180386 [(2,t180387),(8,t180388)])
theorem t148746_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,8,11,0,6,4] [] [] t148746 = true := by
  dsimp only [t148746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180386_ok,t180387_ok,t180388_ok]
  decide +kernel
def t148745 : CertTree := (.conflictDup 0 3 4 6)
theorem t148745_ok : checkTreeNode 12 85 12 [2,1,11,7,9,5,8,0,0,6,4] [] [] t148745 = true := by
  decide +kernel
def t148744 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148744_ok : checkTreeNode 12 85 12 [2,1,0,7,9,5,8,0,0,6,4] [11] [] t148744 = true := by
  decide +kernel
def t148743 : CertTree := (.conflictDup 3 6 7 9)
theorem t148743_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,0,9,11,6,4] [] [] t148743 = true := by
  decide +kernel
def t148742 : CertTree := (.conflictDup 3 6 6 8)
theorem t148742_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,11,9,0,6,4] [] [] t148742 = true := by
  decide +kernel
def t148741 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t148741_ok : checkTreeNode 12 85 12 [2,1,11,7,8,5,0,9,0,6,4] [] [] t148741 = true := by
  decide +kernel
def t148740 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148740_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,0,9,0,6,4] [11] [] t148740 = true := by
  decide +kernel
def t148739 : CertTree := (.branch false t180383 [(2,t180384),(7,t180385)])
theorem t148739_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,9,0,11,6,4] [] [] t148739 = true := by
  dsimp only [t148739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180383_ok,t180384_ok,t180385_ok]
  decide +kernel
def t148738 : CertTree := (.conflictDup 3 6 6 8)
theorem t148738_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,9,11,0,6,4] [] [] t148738 = true := by
  decide +kernel
def t148737 : CertTree := (.conflictDup 0 3 5 7)
theorem t148737_ok : checkTreeNode 12 85 12 [2,1,11,7,8,5,9,0,0,6,4] [] [] t148737 = true := by
  decide +kernel
def t148736 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148736_ok : checkTreeNode 12 85 12 [2,1,0,7,8,5,9,0,0,6,4] [11] [] t148736 = true := by
  decide +kernel
def t148713 : CertTree := (.conflictDup 4 7 7 11)
theorem t148713_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,11,8,7,6,4] [] [] t148713 = true := by
  decide +kernel
def t148712 : CertTree := (.conflictDup 3 6 7 11)
theorem t148712_ok : checkTreeNode 12 85 12 [2,1,0,11,5,9,0,8,7,6,4] [] [] t148712 = true := by
  decide +kernel
def t148711 : CertTree := (.conflictDup 0 3 4 6)
theorem t148711_ok : checkTreeNode 12 85 12 [2,1,11,0,5,9,0,8,7,6,4] [] [] t148711 = true := by
  decide +kernel
def t148710 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148710_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,0,8,7,6,4] [11] [] t148710 = true := by
  decide +kernel
def t148709 : CertTree := (.branch false t180334 [(2,t180335),(5,t180336)])
theorem t148709_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,11,8,7,6,4] [] [] t148709 = true := by
  dsimp only [t148709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180334_ok,t180335_ok,t180336_ok]
  decide +kernel
def t148708 : CertTree := (.conflictDup 3 6 7 11)
theorem t148708_ok : checkTreeNode 12 85 12 [2,1,0,9,5,11,0,8,7,6,4] [] [] t148708 = true := by
  decide +kernel
def t148707 : CertTree := (.conflictDup 2 5 7 11)
theorem t148707_ok : checkTreeNode 12 85 12 [2,1,11,9,5,0,0,8,7,6,4] [] [] t148707 = true := by
  decide +kernel
def t148706 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148706_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,0,8,7,6,4] [11] [] t148706 = true := by
  decide +kernel
def t148705 : CertTree := (.branch false t180331 [(2,t180332),(5,t180333)])
theorem t148705_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,8,11,7,6,4] [] [] t148705 = true := by
  dsimp only [t148705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180331_ok,t180332_ok,t180333_ok]
  decide +kernel
def t148704 : CertTree := (.branch false t180328 [(2,t180329),(7,t180330)])
theorem t148704_ok : checkTreeNode 12 85 12 [2,1,0,9,5,11,8,0,7,6,4] [] [] t148704 = true := by
  dsimp only [t148704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180328_ok,t180329_ok,t180330_ok]
  decide +kernel
def t148703 : CertTree := (.conflictDup 0 3 3 5)
theorem t148703_ok : checkTreeNode 12 85 12 [2,1,11,9,5,0,8,0,7,6,4] [] [] t148703 = true := by
  decide +kernel
def t148702 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148702_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,8,0,7,6,4] [11] [] t148702 = true := by
  decide +kernel
def t148701 : CertTree := (.conflictDup 4 7 7 11)
theorem t148701_ok : checkTreeNode 12 85 12 [2,1,0,0,5,11,9,7,8,6,4] [] [] t148701 = true := by
  decide +kernel
def t148700 : CertTree := (.conflictDup 3 5 6 8)
theorem t148700_ok : checkTreeNode 12 85 12 [2,1,0,11,5,0,9,7,8,6,4] [] [] t148700 = true := by
  decide +kernel
def t148699 : CertTree := (.conflictDup 0 3 8 10)
theorem t148699_ok : checkTreeNode 12 85 12 [2,1,11,0,5,0,9,7,8,6,4] [] [] t148699 = true := by
  decide +kernel
def t148698 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148698_ok : checkTreeNode 12 85 12 [2,1,0,0,5,0,9,7,8,6,4] [11] [] t148698 = true := by
  decide +kernel
def t148697 : CertTree := (.conflictDup 5 7 8 10)
theorem t148697_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,8,7,11,6,4] [] [] t148697 = true := by
  decide +kernel
def t148696 : CertTree := (.branch false t180325 [(2,t180326),(8,t180327)])
theorem t148696_ok : checkTreeNode 12 85 12 [2,1,0,11,5,9,8,7,0,6,4] [] [] t148696 = true := by
  dsimp only [t148696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180325_ok,t180326_ok,t180327_ok]
  decide +kernel
def t148695 : CertTree := (.conflictDup 0 3 4 6)
theorem t148695_ok : checkTreeNode 12 85 12 [2,1,11,0,5,9,8,7,0,6,4] [] [] t148695 = true := by
  decide +kernel
def t148694 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148694_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,8,7,0,6,4] [11] [] t148694 = true := by
  decide +kernel
def t148693 : CertTree := (.branch false t180322 [(2,t180323),(5,t180324)])
theorem t148693_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,8,7,11,6,4] [] [] t148693 = true := by
  dsimp only [t148693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180322_ok,t180323_ok,t180324_ok]
  decide +kernel
def t148692 : CertTree := (.branch false t180319 [(2,t180320),(8,t180321)])
theorem t148692_ok : checkTreeNode 12 85 12 [2,1,0,9,5,11,8,7,0,6,4] [] [] t148692 = true := by
  dsimp only [t148692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180319_ok,t180320_ok,t180321_ok]
  decide +kernel
def t148691 : CertTree := (.conflictDup 0 3 3 5)
theorem t148691_ok : checkTreeNode 12 85 12 [2,1,11,9,5,0,8,7,0,6,4] [] [] t148691 = true := by
  decide +kernel
def t148690 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148690_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,8,7,0,6,4] [11] [] t148690 = true := by
  decide +kernel
def t148689 : CertTree := (.conflictDup 5 7 8 11)
theorem t148689_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,11,7,9,6,4] [] [] t148689 = true := by
  decide +kernel
def t148688 : CertTree := (.conflictDup 3 5 7 9)
theorem t148688_ok : checkTreeNode 12 85 12 [2,1,0,11,5,8,0,7,9,6,4] [] [] t148688 = true := by
  decide +kernel
def t148687 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t148687_ok : checkTreeNode 12 85 12 [2,1,11,0,5,8,0,7,9,6,4] [] [] t148687 = true := by
  decide +kernel
def t148686 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148686_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,0,7,9,6,4] [11] [] t148686 = true := by
  decide +kernel
def t148685 : CertTree := (.conflictDup 5 7 8 10)
theorem t148685_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,9,7,11,6,4] [] [] t148685 = true := by
  decide +kernel
def t148684 : CertTree := (.conflictDup 3 5 6 8)
theorem t148684_ok : checkTreeNode 12 85 12 [2,1,0,11,5,8,9,7,0,6,4] [] [] t148684 = true := by
  decide +kernel
def t148683 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t148683_ok : checkTreeNode 12 85 12 [2,1,11,0,5,8,9,7,0,6,4] [] [] t148683 = true := by
  decide +kernel
def t148682 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148682_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,9,7,0,6,4] [11] [] t148682 = true := by
  decide +kernel
def t148681 : CertTree := (.branch false t180316 [(2,t180317),(6,t180318)])
theorem t148681_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,0,7,11,6,4] [] [] t148681 = true := by
  dsimp only [t148681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180316_ok,t180317_ok,t180318_ok]
  decide +kernel
def t148680 : CertTree := (.branch false t180313 [(2,t180314),(8,t180315)])
theorem t148680_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,11,7,0,6,4] [] [] t148680 = true := by
  dsimp only [t148680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180313_ok,t180314_ok,t180315_ok]
  decide +kernel
def t148679 : CertTree := (.conflictDup 0 3 3 5)
theorem t148679_ok : checkTreeNode 12 85 12 [2,1,11,9,5,8,0,7,0,6,4] [] [] t148679 = true := by
  decide +kernel
def t148678 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148678_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,0,7,0,6,4] [11] [] t148678 = true := by
  decide +kernel
def t148677 : CertTree := (.branch false t180310 [(2,t180311),(5,t180312)])
theorem t148677_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,11,7,9,6,4] [] [] t148677 = true := by
  dsimp only [t148677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180310_ok,t180311_ok,t180312_ok]
  decide +kernel
def t148676 : CertTree := (.conflictDup 4 6 7 9)
theorem t148676_ok : checkTreeNode 12 85 12 [2,1,0,8,5,11,0,7,9,6,4] [] [] t148676 = true := by
  decide +kernel
def t148675 : CertTree := (.conflictDup 2 4 8 11)
theorem t148675_ok : checkTreeNode 12 85 12 [2,1,11,8,5,0,0,7,9,6,4] [] [] t148675 = true := by
  decide +kernel
def t148674 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148674_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,0,7,9,6,4] [11] [] t148674 = true := by
  decide +kernel
def t148673 : CertTree := (.branch false t180307 [(2,t180308),(5,t180309)])
theorem t148673_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,9,7,11,6,4] [] [] t148673 = true := by
  dsimp only [t148673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180307_ok,t180308_ok,t180309_ok]
  decide +kernel
def t148672 : CertTree := (.conflictDup 4 6 6 8)
theorem t148672_ok : checkTreeNode 12 85 12 [2,1,0,8,5,11,9,7,0,6,4] [] [] t148672 = true := by
  decide +kernel
def t148671 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t148671_ok : checkTreeNode 12 85 12 [2,1,11,8,5,0,9,7,0,6,4] [] [] t148671 = true := by
  decide +kernel
def t148670 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148670_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,9,7,0,6,4] [11] [] t148670 = true := by
  decide +kernel
def t148669 : CertTree := (.branch false t180304 [(2,t180305),(6,t180306)])
theorem t148669_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,0,7,11,6,4] [] [] t148669 = true := by
  dsimp only [t148669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180304_ok,t180305_ok,t180306_ok]
  decide +kernel
def t148668 : CertTree := (.branch false t180301 [(2,t180302),(8,t180303)])
theorem t148668_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,11,7,0,6,4] [] [] t148668 = true := by
  dsimp only [t148668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180301_ok,t180302_ok,t180303_ok]
  decide +kernel
def t148667 : CertTree := (.conflictDup 0 3 4 6)
theorem t148667_ok : checkTreeNode 12 85 12 [2,1,11,8,5,9,0,7,0,6,4] [] [] t148667 = true := by
  decide +kernel
def t148666 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148666_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,0,7,0,6,4] [11] [] t148666 = true := by
  decide +kernel
def t109375 : CertTree := (.branch false t148808 [(2,t148809),(3,t148810),(6,t148811)])
theorem t109375_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,0,9,8,6,4] [] [] t109375 = true := by
  dsimp only [t109375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148808_ok,t148809_ok,t148810_ok,t148811_ok]
  decide +kernel
def t109374 : CertTree := (.branch false t148804 [(2,t148805),(6,t148806),(7,t148807)])
theorem t109374_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,0,0,8,6,4] [] [] t109374 = true := by
  dsimp only [t109374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148804_ok,t148805_ok,t148806_ok,t148807_ok]
  decide +kernel
def t109373 : CertTree := (.branch false t148800 [(2,t148801),(3,t148802),(6,t148803)])
theorem t109373_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,0,8,9,6,4] [] [] t109373 = true := by
  dsimp only [t109373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148800_ok,t148801_ok,t148802_ok,t148803_ok]
  decide +kernel
def t109372 : CertTree := (.branch false t148796 [(2,t148797),(3,t148798),(8,t148799)])
theorem t109372_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,9,8,0,6,4] [] [] t109372 = true := by
  dsimp only [t109372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148796_ok,t148797_ok,t148798_ok,t148799_ok]
  decide +kernel
def t109371 : CertTree := (.branch false t148792 [(2,t148793),(6,t148794),(8,t148795)])
theorem t109371_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,0,8,0,6,4] [] [] t109371 = true := by
  dsimp only [t109371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148792_ok,t148793_ok,t148794_ok,t148795_ok]
  decide +kernel
def t109370 : CertTree := (.branch false t148788 [(2,t148789),(3,t148790),(7,t148791)])
theorem t109370_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,8,0,9,6,4] [] [] t109370 = true := by
  dsimp only [t109370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148788_ok,t148789_ok,t148790_ok,t148791_ok]
  decide +kernel
def t109369 : CertTree := (.branch false t148784 [(2,t148785),(3,t148786),(8,t148787)])
theorem t109369_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,8,9,0,6,4] [] [] t109369 = true := by
  dsimp only [t109369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148784_ok,t148785_ok,t148786_ok,t148787_ok]
  decide +kernel
def t109368 : CertTree := (.branch false t148780 [(2,t148781),(7,t148782),(8,t148783)])
theorem t109368_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,8,0,0,6,4] [] [] t109368 = true := by
  dsimp only [t109368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148780_ok,t148781_ok,t148782_ok,t148783_ok]
  decide +kernel
def t109367 : CertTree := (.branch false t148776 [(2,t148777),(6,t148778),(8,t148779)])
theorem t109367_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,0,9,0,6,4] [] [] t109367 = true := by
  dsimp only [t109367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148776_ok,t148777_ok,t148778_ok,t148779_ok]
  decide +kernel
def t109366 : CertTree := (.branch false t148772 [(2,t148773),(7,t148774),(8,t148775)])
theorem t109366_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,9,0,0,6,4] [] [] t109366 = true := by
  dsimp only [t109366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148772_ok,t148773_ok,t148774_ok,t148775_ok]
  decide +kernel
def t109365 : CertTree := (.branch false t148768 [(2,t148769),(4,t148770),(6,t148771)])
theorem t109365_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,0,9,8,6,4] [] [] t109365 = true := by
  dsimp only [t109365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148768_ok,t148769_ok,t148770_ok,t148771_ok]
  decide +kernel
def t109364 : CertTree := (.branch false t148764 [(2,t148765),(4,t148766),(6,t148767)])
theorem t109364_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,0,8,9,6,4] [] [] t109364 = true := by
  dsimp only [t109364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148764_ok,t148765_ok,t148766_ok,t148767_ok]
  decide +kernel
def t109363 : CertTree := (.branch false t148760 [(2,t148761),(4,t148762),(8,t148763)])
theorem t109363_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,9,8,0,6,4] [] [] t109363 = true := by
  dsimp only [t109363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148760_ok,t148761_ok,t148762_ok,t148763_ok]
  decide +kernel
def t109362 : CertTree := (.branch false t148756 [(2,t148757),(6,t148758),(8,t148759)])
theorem t109362_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,0,8,0,6,4] [] [] t109362 = true := by
  dsimp only [t109362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148756_ok,t148757_ok,t148758_ok,t148759_ok]
  decide +kernel
def t109361 : CertTree := (.branch false t148752 [(2,t148753),(4,t148754),(7,t148755)])
theorem t109361_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,8,0,9,6,4] [] [] t109361 = true := by
  dsimp only [t109361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148752_ok,t148753_ok,t148754_ok,t148755_ok]
  decide +kernel
def t109360 : CertTree := (.branch false t148748 [(2,t148749),(4,t148750),(8,t148751)])
theorem t109360_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,8,9,0,6,4] [] [] t109360 = true := by
  dsimp only [t109360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148748_ok,t148749_ok,t148750_ok,t148751_ok]
  decide +kernel
def t109359 : CertTree := (.branch false t148744 [(2,t148745),(7,t148746),(8,t148747)])
theorem t109359_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,8,0,0,6,4] [] [] t109359 = true := by
  dsimp only [t109359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148744_ok,t148745_ok,t148746_ok,t148747_ok]
  decide +kernel
def t109358 : CertTree := (.branch false t148740 [(2,t148741),(6,t148742),(8,t148743)])
theorem t109358_ok : checkTreeNode 12 85 11 [2,1,0,7,8,5,0,9,0,6,4] [] [] t109358 = true := by
  dsimp only [t109358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148740_ok,t148741_ok,t148742_ok,t148743_ok]
  decide +kernel
def t109357 : CertTree := (.branch false t148736 [(2,t148737),(7,t148738),(8,t148739)])
theorem t109357_ok : checkTreeNode 12 85 11 [2,1,0,7,8,5,9,0,0,6,4] [] [] t109357 = true := by
  dsimp only [t109357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148736_ok,t148737_ok,t148738_ok,t148739_ok]
  decide +kernel
def t109096 : CertTree := (.branch false t148710 [(2,t148711),(3,t148712),(6,t148713)])
theorem t109096_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,0,8,7,6,4] [] [] t109096 = true := by
  dsimp only [t109096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148710_ok,t148711_ok,t148712_ok,t148713_ok]
  decide +kernel
def t109095 : CertTree := (.branch false t148706 [(2,t148707),(5,t148708),(6,t148709)])
theorem t109095_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,0,8,7,6,4] [] [] t109095 = true := by
  dsimp only [t109095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148706_ok,t148707_ok,t148708_ok,t148709_ok]
  decide +kernel
def t109094 : CertTree := (.branch false t148702 [(2,t148703),(5,t148704),(7,t148705)])
theorem t109094_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,8,0,7,6,4] [] [] t109094 = true := by
  dsimp only [t109094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148702_ok,t148703_ok,t148704_ok,t148705_ok]
  decide +kernel
def t109093 : CertTree := (.branch false t148698 [(2,t148699),(3,t148700),(5,t148701)])
theorem t109093_ok : checkTreeNode 12 85 11 [2,1,0,0,5,0,9,7,8,6,4] [] [] t109093 = true := by
  dsimp only [t109093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148698_ok,t148699_ok,t148700_ok,t148701_ok]
  decide +kernel
def t109092 : CertTree := (.branch false t148694 [(2,t148695),(3,t148696),(8,t148697)])
theorem t109092_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,8,7,0,6,4] [] [] t109092 = true := by
  dsimp only [t109092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148694_ok,t148695_ok,t148696_ok,t148697_ok]
  decide +kernel
def t109091 : CertTree := (.branch false t148690 [(2,t148691),(5,t148692),(8,t148693)])
theorem t109091_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,8,7,0,6,4] [] [] t109091 = true := by
  dsimp only [t109091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148690_ok,t148691_ok,t148692_ok,t148693_ok]
  decide +kernel
def t109090 : CertTree := (.branch false t148686 [(2,t148687),(3,t148688),(6,t148689)])
theorem t109090_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,0,7,9,6,4] [] [] t109090 = true := by
  dsimp only [t109090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148686_ok,t148687_ok,t148688_ok,t148689_ok]
  decide +kernel
def t109089 : CertTree := (.branch false t148682 [(2,t148683),(3,t148684),(8,t148685)])
theorem t109089_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,9,7,0,6,4] [] [] t109089 = true := by
  dsimp only [t109089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148682_ok,t148683_ok,t148684_ok,t148685_ok]
  decide +kernel
def t109088 : CertTree := (.branch false t148678 [(2,t148679),(6,t148680),(8,t148681)])
theorem t109088_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,0,7,0,6,4] [] [] t109088 = true := by
  dsimp only [t109088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148678_ok,t148679_ok,t148680_ok,t148681_ok]
  decide +kernel
def t109087 : CertTree := (.branch false t148674 [(2,t148675),(5,t148676),(6,t148677)])
theorem t109087_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,0,7,9,6,4] [] [] t109087 = true := by
  dsimp only [t109087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148674_ok,t148675_ok,t148676_ok,t148677_ok]
  decide +kernel
def t109086 : CertTree := (.branch false t148670 [(2,t148671),(5,t148672),(8,t148673)])
theorem t109086_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,9,7,0,6,4] [] [] t109086 = true := by
  dsimp only [t109086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148670_ok,t148671_ok,t148672_ok,t148673_ok]
  decide +kernel
def t109085 : CertTree := (.branch false t148666 [(2,t148667),(6,t148668),(8,t148669)])
theorem t109085_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,0,7,0,6,4] [] [] t109085 = true := by
  dsimp only [t109085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148666_ok,t148667_ok,t148668_ok,t148669_ok]
  decide +kernel
def t71498 : CertTree := (.advance 9 11 t109375)
theorem t71498_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,9,8,6,4] [] [] t71498 = true := by
  dsimp only [t71498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109375_ok]
  decide +kernel
def t71497 : CertTree := (.conflictDup 5 7 8 10)
theorem t71497_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,9,0,8,6,4] [] [] t71497 = true := by
  decide +kernel
def t71496 : CertTree := (.advance 9 11 t109374)
theorem t71496_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,0,0,8,6,4] [] [] t71496 = true := by
  dsimp only [t71496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109374_ok]
  decide +kernel
def t71495 : CertTree := (.conflictDup 1 3 9 11)
theorem t71495_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,0,0,8,6,4] [] [] t71495 = true := by
  decide +kernel
def t71494 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t71494_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,0,8,6,4] [9] [] t71494 = true := by
  decide +kernel
def t71493 : CertTree := (.advance 9 11 t109373)
theorem t71493_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,8,9,6,4] [] [] t71493 = true := by
  dsimp only [t71493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109373_ok]
  decide +kernel
def t71492 : CertTree := (.advance 9 11 t109372)
theorem t71492_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,9,8,0,6,4] [] [] t71492 = true := by
  dsimp only [t71492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109372_ok]
  decide +kernel
def t71491 : CertTree := (.advance 9 11 t109371)
theorem t71491_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,0,8,0,6,4] [] [] t71491 = true := by
  dsimp only [t71491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109371_ok]
  decide +kernel
def t71490 : CertTree := (.conflictDup 1 3 9 11)
theorem t71490_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,0,8,0,6,4] [] [] t71490 = true := by
  decide +kernel
def t71489 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71489_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,8,0,6,4] [9] [] t71489 = true := by
  decide +kernel
def t71488 : CertTree := (.advance 9 11 t109370)
theorem t71488_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,0,9,6,4] [] [] t71488 = true := by
  dsimp only [t71488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109370_ok]
  decide +kernel
def t71487 : CertTree := (.advance 9 11 t109369)
theorem t71487_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,9,0,6,4] [] [] t71487 = true := by
  dsimp only [t71487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109369_ok]
  decide +kernel
def t71486 : CertTree := (.advance 9 11 t109368)
theorem t71486_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,8,0,0,6,4] [] [] t71486 = true := by
  dsimp only [t71486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109368_ok]
  decide +kernel
def t71485 : CertTree := (.conflictDup 1 3 9 11)
theorem t71485_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,8,0,0,6,4] [] [] t71485 = true := by
  decide +kernel
def t71484 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71484_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,0,0,6,4] [9] [] t71484 = true := by
  decide +kernel
def t71483 : CertTree := (.conflictDup 3 5 8 10)
theorem t71483_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,0,9,6,4] [] [] t71483 = true := by
  decide +kernel
def t71482 : CertTree := (.advance 9 11 t109367)
theorem t71482_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,9,0,6,4] [] [] t71482 = true := by
  dsimp only [t71482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109367_ok]
  decide +kernel
def t71481 : CertTree := (.advance 9 11 t109366)
theorem t71481_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,9,0,0,6,4] [] [] t71481 = true := by
  dsimp only [t71481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109366_ok]
  decide +kernel
def t71480 : CertTree := (.conflictDup 1 3 9 11)
theorem t71480_ok : checkTreeNode 12 85 10 [2,1,9,8,7,5,0,0,0,6,4] [] [] t71480 = true := by
  decide +kernel
def t71479 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t71479_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,0,0,6,4] [9] [] t71479 = true := by
  decide +kernel
def t71478 : CertTree := (.advance 9 11 t109365)
theorem t71478_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,9,8,6,4] [] [] t71478 = true := by
  dsimp only [t71478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109365_ok]
  decide +kernel
def t71477 : CertTree := (.conflictDup 5 7 8 10)
theorem t71477_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,0,8,6,4] [] [] t71477 = true := by
  decide +kernel
def t71476 : CertTree := (.conflictDup 4 6 8 10)
theorem t71476_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,0,8,6,4] [] [] t71476 = true := by
  decide +kernel
def t71475 : CertTree := (.conflictDup 1 3 9 11)
theorem t71475_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,0,8,6,4] [] [] t71475 = true := by
  decide +kernel
def t71474 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t71474_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,0,8,6,4] [9] [] t71474 = true := by
  decide +kernel
def t71473 : CertTree := (.advance 9 11 t109364)
theorem t71473_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,8,9,6,4] [] [] t71473 = true := by
  dsimp only [t71473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109364_ok]
  decide +kernel
def t71472 : CertTree := (.advance 9 11 t109363)
theorem t71472_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,8,0,6,4] [] [] t71472 = true := by
  dsimp only [t71472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109363_ok]
  decide +kernel
def t71471 : CertTree := (.advance 9 11 t109362)
theorem t71471_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,8,0,6,4] [] [] t71471 = true := by
  dsimp only [t71471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109362_ok]
  decide +kernel
def t71470 : CertTree := (.conflictDup 1 3 9 11)
theorem t71470_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,8,0,6,4] [] [] t71470 = true := by
  decide +kernel
def t71469 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71469_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,8,0,6,4] [9] [] t71469 = true := by
  decide +kernel
def t71468 : CertTree := (.advance 9 11 t109361)
theorem t71468_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,0,9,6,4] [] [] t71468 = true := by
  dsimp only [t71468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109361_ok]
  decide +kernel
def t71467 : CertTree := (.advance 9 11 t109360)
theorem t71467_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,9,0,6,4] [] [] t71467 = true := by
  dsimp only [t71467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109360_ok]
  decide +kernel
def t71466 : CertTree := (.advance 9 11 t109359)
theorem t71466_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,8,0,0,6,4] [] [] t71466 = true := by
  dsimp only [t71466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109359_ok]
  decide +kernel
def t71465 : CertTree := (.conflictDup 1 3 9 11)
theorem t71465_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,8,0,0,6,4] [] [] t71465 = true := by
  decide +kernel
def t71464 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71464_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,0,0,6,4] [9] [] t71464 = true := by
  decide +kernel
def t71463 : CertTree := (.conflictDup 3 5 8 10)
theorem t71463_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,0,9,6,4] [] [] t71463 = true := by
  decide +kernel
def t71462 : CertTree := (.advance 9 11 t109358)
theorem t71462_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,9,0,6,4] [] [] t71462 = true := by
  dsimp only [t71462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109358_ok]
  decide +kernel
def t71461 : CertTree := (.advance 9 11 t109357)
theorem t71461_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,9,0,0,6,4] [] [] t71461 = true := by
  dsimp only [t71461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109357_ok]
  decide +kernel
def t71460 : CertTree := (.conflictDup 1 3 9 11)
theorem t71460_ok : checkTreeNode 12 85 10 [2,1,9,7,8,5,0,0,0,6,4] [] [] t71460 = true := by
  decide +kernel
def t71459 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t71459_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,0,0,6,4] [9] [] t71459 = true := by
  decide +kernel
def t71198 : CertTree := (.conflictDup 6 8 8 11)
theorem t71198_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,9,8,7,6,4] [] [] t71198 = true := by
  decide +kernel
def t71197 : CertTree := (.advance 9 11 t109096)
theorem t71197_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,0,8,7,6,4] [] [] t71197 = true := by
  dsimp only [t71197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109096_ok]
  decide +kernel
def t71196 : CertTree := (.advance 9 11 t109095)
theorem t71196_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,0,8,7,6,4] [] [] t71196 = true := by
  dsimp only [t71196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109095_ok]
  decide +kernel
def t71195 : CertTree := (.conflictDup 1 3 9 11)
theorem t71195_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,0,8,7,6,4] [] [] t71195 = true := by
  decide +kernel
def t71194 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t71194_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,0,8,7,6,4] [9] [] t71194 = true := by
  decide +kernel
def t71193 : CertTree := (.conflictDup 6 8 8 11)
theorem t71193_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,9,7,6,4] [] [] t71193 = true := by
  decide +kernel
def t71192 : CertTree := (.conflictDup 5 7 8 11)
theorem t71192_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,8,0,7,6,4] [] [] t71192 = true := by
  decide +kernel
def t71191 : CertTree := (.advance 9 11 t109094)
theorem t71191_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,8,0,7,6,4] [] [] t71191 = true := by
  dsimp only [t71191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109094_ok]
  decide +kernel
def t71190 : CertTree := (.conflictDup 1 3 9 11)
theorem t71190_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,8,0,7,6,4] [] [] t71190 = true := by
  decide +kernel
def t71189 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71189_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,0,7,6,4] [9] [] t71189 = true := by
  decide +kernel
def t71188 : CertTree := (.advance 9 11 t109093)
theorem t71188_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,9,7,8,6,4] [] [] t71188 = true := by
  dsimp only [t71188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109093_ok]
  decide +kernel
def t71187 : CertTree := (.conflictDup 4 6 8 10)
theorem t71187_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,0,7,8,6,4] [] [] t71187 = true := by
  decide +kernel
def t71186 : CertTree := (.conflictDup 3 5 8 10)
theorem t71186_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,0,7,8,6,4] [] [] t71186 = true := by
  decide +kernel
def t71185 : CertTree := (.conflictDup 1 3 9 11)
theorem t71185_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,0,7,8,6,4] [] [] t71185 = true := by
  decide +kernel
def t71184 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t71184_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,0,7,8,6,4] [9] [] t71184 = true := by
  decide +kernel
def t71183 : CertTree := (.conflictDup 6 8 8 10)
theorem t71183_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,7,9,6,4] [] [] t71183 = true := by
  decide +kernel
def t71182 : CertTree := (.advance 9 11 t109092)
theorem t71182_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,8,7,0,6,4] [] [] t71182 = true := by
  dsimp only [t71182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109092_ok]
  decide +kernel
def t71181 : CertTree := (.advance 9 11 t109091)
theorem t71181_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,8,7,0,6,4] [] [] t71181 = true := by
  dsimp only [t71181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109091_ok]
  decide +kernel
def t71180 : CertTree := (.conflictDup 1 3 9 11)
theorem t71180_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,8,7,0,6,4] [] [] t71180 = true := by
  decide +kernel
def t71179 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71179_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,7,0,6,4] [9] [] t71179 = true := by
  decide +kernel
def t71178 : CertTree := (.advance 9 11 t109090)
theorem t71178_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,0,7,9,6,4] [] [] t71178 = true := by
  dsimp only [t71178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109090_ok]
  decide +kernel
def t71177 : CertTree := (.advance 9 11 t109089)
theorem t71177_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,9,7,0,6,4] [] [] t71177 = true := by
  dsimp only [t71177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109089_ok]
  decide +kernel
def t71176 : CertTree := (.advance 9 11 t109088)
theorem t71176_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,0,7,0,6,4] [] [] t71176 = true := by
  dsimp only [t71176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109088_ok]
  decide +kernel
def t71175 : CertTree := (.conflictDup 1 3 9 11)
theorem t71175_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,0,7,0,6,4] [] [] t71175 = true := by
  decide +kernel
def t71174 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71174_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,0,7,0,6,4] [9] [] t71174 = true := by
  decide +kernel
def t71173 : CertTree := (.advance 9 11 t109087)
theorem t71173_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,0,7,9,6,4] [] [] t71173 = true := by
  dsimp only [t71173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109087_ok]
  decide +kernel
def t71172 : CertTree := (.advance 9 11 t109086)
theorem t71172_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,9,7,0,6,4] [] [] t71172 = true := by
  dsimp only [t71172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109086_ok]
  decide +kernel
def t71171 : CertTree := (.advance 9 11 t109085)
theorem t71171_ok : checkTreeNode 12 85 10 [2,1,0,8,5,9,0,7,0,6,4] [] [] t71171 = true := by
  dsimp only [t71171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109085_ok]
  decide +kernel
def t71170 : CertTree := (.conflictDup 1 3 9 11)
theorem t71170_ok : checkTreeNode 12 85 10 [2,1,9,8,5,0,0,7,0,6,4] [] [] t71170 = true := by
  decide +kernel
def t71169 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71169_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,0,7,0,6,4] [9] [] t71169 = true := by
  decide +kernel
def t38385 : CertTree := (.branch false t71494 [(2,t71495),(3,t71496),(6,t71497),(7,t71498)])
theorem t38385_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,0,8,6,4] [] [] t38385 = true := by
  dsimp only [t38385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71494_ok,t71495_ok,t71496_ok,t71497_ok,t71498_ok]
  decide +kernel
def t38384 : CertTree := (.branch false t71489 [(2,t71490),(3,t71491),(6,t71492),(8,t71493)])
theorem t38384_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,8,0,6,4] [] [] t38384 = true := by
  dsimp only [t38384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71489_ok,t71490_ok,t71491_ok,t71492_ok,t71493_ok]
  decide +kernel
def t38383 : CertTree := (.branch false t71484 [(2,t71485),(3,t71486),(7,t71487),(8,t71488)])
theorem t38383_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,8,0,0,6,4] [] [] t38383 = true := by
  dsimp only [t38383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71484_ok,t71485_ok,t71486_ok,t71487_ok,t71488_ok]
  decide +kernel
def t38382 : CertTree := (.branch false t71479 [(2,t71480),(6,t71481),(7,t71482),(8,t71483)])
theorem t38382_ok : checkTreeNode 12 85 9 [2,1,0,8,7,5,0,0,0,6,4] [] [] t38382 = true := by
  dsimp only [t38382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71479_ok,t71480_ok,t71481_ok,t71482_ok,t71483_ok]
  decide +kernel
def t38381 : CertTree := (.dual 10000 [(526,p 0xbaa890730739468c41862083102),(3685,p 0x5513c73982108)] [])
theorem t38381_ok : checkTreeNode 12 85 9 [2,1,8,0,7,5,0,0,0,6,4] [] [] t38381 = true := by
  decide +kernel
def t38380 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t38380_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,0,0,6,4] [8] [] t38380 = true := by
  decide +kernel
def t38379 : CertTree := (.branch false t71474 [(2,t71475),(4,t71476),(6,t71477),(7,t71478)])
theorem t38379_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,0,8,6,4] [] [] t38379 = true := by
  dsimp only [t38379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71474_ok,t71475_ok,t71476_ok,t71477_ok,t71478_ok]
  decide +kernel
def t38378 : CertTree := (.branch false t71469 [(2,t71470),(4,t71471),(6,t71472),(8,t71473)])
theorem t38378_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,8,0,6,4] [] [] t38378 = true := by
  dsimp only [t38378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71469_ok,t71470_ok,t71471_ok,t71472_ok,t71473_ok]
  decide +kernel
def t38377 : CertTree := (.branch false t71464 [(2,t71465),(4,t71466),(7,t71467),(8,t71468)])
theorem t38377_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,8,0,0,6,4] [] [] t38377 = true := by
  dsimp only [t38377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71464_ok,t71465_ok,t71466_ok,t71467_ok,t71468_ok]
  decide +kernel
def t38376 : CertTree := (.branch false t71459 [(2,t71460),(6,t71461),(7,t71462),(8,t71463)])
theorem t38376_ok : checkTreeNode 12 85 9 [2,1,0,7,8,5,0,0,0,6,4] [] [] t38376 = true := by
  dsimp only [t38376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71459_ok,t71460_ok,t71461_ok,t71462_ok,t71463_ok]
  decide +kernel
def t38375 : CertTree := (.dual 8 [(1,p 0x2eaa241cc3462902946),(1,p 0x174511ce61a2948),(1,p 0x2239ce)] [])
theorem t38375_ok : checkTreeNode 12 85 9 [2,1,8,7,0,5,0,0,0,6,4] [] [] t38375 = true := by
  decide +kernel
def t38374 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t38374_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,0,0,6,4] [8] [] t38374 = true := by
  decide +kernel
def t38241 : CertTree := (.branch false t71194 [(2,t71195),(3,t71196),(5,t71197),(6,t71198)])
theorem t38241_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,8,7,6,4] [] [] t38241 = true := by
  dsimp only [t38241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71194_ok,t71195_ok,t71196_ok,t71197_ok,t71198_ok]
  decide +kernel
def t38240 : CertTree := (.branch false t71189 [(2,t71190),(3,t71191),(5,t71192),(7,t71193)])
theorem t38240_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,0,7,6,4] [] [] t38240 = true := by
  dsimp only [t38240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71189_ok,t71190_ok,t71191_ok,t71192_ok,t71193_ok]
  decide +kernel
def t38239 : CertTree := (.conflictDup 4 6 8 10)
theorem t38239_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,0,7,6,4] [] [] t38239 = true := by
  decide +kernel
def t38238 : CertTree := (.conflictDup 3 5 8 10)
theorem t38238_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,0,7,6,4] [] [] t38238 = true := by
  decide +kernel
def t38237 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t38237_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,0,7,6,4] [] [] t38237 = true := by
  decide +kernel
def t38236 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t38236_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,0,7,6,4] [8] [] t38236 = true := by
  decide +kernel
def t38235 : CertTree := (.branch false t71184 [(2,t71185),(3,t71186),(5,t71187),(6,t71188)])
theorem t38235_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,7,8,6,4] [] [] t38235 = true := by
  dsimp only [t38235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71184_ok,t71185_ok,t71186_ok,t71187_ok,t71188_ok]
  decide +kernel
def t38234 : CertTree := (.branch false t71179 [(2,t71180),(3,t71181),(5,t71182),(8,t71183)])
theorem t38234_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,7,0,6,4] [] [] t38234 = true := by
  dsimp only [t38234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71179_ok,t71180_ok,t71181_ok,t71182_ok,t71183_ok]
  decide +kernel
def t38233 : CertTree := (.branch false t71174 [(2,t71175),(3,t71176),(6,t71177),(8,t71178)])
theorem t38233_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,7,0,6,4] [] [] t38233 = true := by
  dsimp only [t38233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71174_ok,t71175_ok,t71176_ok,t71177_ok,t71178_ok]
  decide +kernel
def t38232 : CertTree := (.branch false t71169 [(2,t71170),(5,t71171),(6,t71172),(8,t71173)])
theorem t38232_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,7,0,6,4] [] [] t38232 = true := by
  dsimp only [t38232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71169_ok,t71170_ok,t71171_ok,t71172_ok,t71173_ok]
  decide +kernel
def t38231 : CertTree := (.dual 1 [(1,p 0x4a523c63182108)] [])
theorem t38231_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,7,0,6,4] [] [] t38231 = true := by
  decide +kernel
def t38230 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38230_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,7,0,6,4] [8] [] t38230 = true := by
  decide +kernel
def t19165 : CertTree := (.branch false t38380 [(2,t38381),(3,t38382),(6,t38383),(7,t38384),(8,t38385)])
theorem t19165_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,0,0,0,6,4] [] [] t19165 = true := by
  dsimp only [t19165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38380_ok,t38381_ok,t38382_ok,t38383_ok,t38384_ok,t38385_ok]
  decide +kernel
def t19164 : CertTree := (.branch false t38374 [(2,t38375),(4,t38376),(6,t38377),(7,t38378),(8,t38379)])
theorem t19164_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,0,0,0,6,4] [] [] t19164 = true := by
  dsimp only [t19164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38374_ok,t38375_ok,t38376_ok,t38377_ok,t38378_ok,t38379_ok]
  decide +kernel
def t19163 : CertTree := (.conflictDup 0 3 9 11)
theorem t19163_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,0,0,0,6,4] [] [] t19163 = true := by
  decide +kernel
def t19162 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t19162_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,0,6,4] [7] [] t19162 = true := by
  decide +kernel
def t19126 : CertTree := (.branch false t38236 [(2,t38237),(3,t38238),(5,t38239),(6,t38240),(7,t38241)])
theorem t19126_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,7,6,4] [] [] t19126 = true := by
  dsimp only [t19126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38236_ok,t38237_ok,t38238_ok,t38239_ok,t38240_ok,t38241_ok]
  decide +kernel
def t19125 : CertTree := (.branch false t38230 [(2,t38231),(3,t38232),(5,t38233),(6,t38234),(8,t38235)])
theorem t19125_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,7,0,6,4] [] [] t19125 = true := by
  dsimp only [t19125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38230_ok,t38231_ok,t38232_ok,t38233_ok,t38234_ok,t38235_ok]
  decide +kernel
end Pure12L85
