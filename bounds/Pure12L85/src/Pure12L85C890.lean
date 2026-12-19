import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210007 : CertTree := (.conflictDup 1 4 7 10)
theorem t210007_ok : checkTreeNode 12 85 16 [3,1,15,12,5,8,6,10,11,7,2] [] [] t210007 = true := by
  decide +kernel
def t210006 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210006_ok : checkTreeNode 12 85 16 [3,1,0,12,5,8,6,10,11,7,2] [15] [] t210006 = true := by
  decide +kernel
def t207255 : CertTree := (.branch false t210006 [(2,t210007)])
theorem t207255_ok : checkTreeNode 12 85 15 [3,1,0,12,5,8,6,10,11,7,2] [] [] t207255 = true := by
  dsimp only [t207255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210006_ok,t210007_ok]
  decide +kernel
def t207254 : CertTree := (.conflictDup 5 7 8 11)
theorem t207254_ok : checkTreeNode 12 85 15 [3,1,8,0,5,14,6,10,7,11,2] [] [] t207254 = true := by
  decide +kernel
def t207253 : CertTree := (.conflictDup 1 5 7 10)
theorem t207253_ok : checkTreeNode 12 85 15 [3,1,8,14,5,0,6,10,7,11,2] [] [] t207253 = true := by
  decide +kernel
def t207252 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207252_ok : checkTreeNode 12 85 15 [3,1,8,0,5,0,6,10,7,11,2] [14] [] t207252 = true := by
  decide +kernel
def t207251 : CertTree := (.conflictDup 6 8 8 11)
theorem t207251_ok : checkTreeNode 12 85 15 [3,1,8,0,5,10,6,14,7,11,2] [] [] t207251 = true := by
  decide +kernel
def t207250 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t207250_ok : checkTreeNode 12 85 15 [3,1,8,14,5,10,6,0,7,11,2] [] [] t207250 = true := by
  decide +kernel
def t207249 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t207249_ok : checkTreeNode 12 85 15 [3,1,8,0,5,10,6,0,7,11,2] [14] [] t207249 = true := by
  decide +kernel
def t207248 : CertTree := (.conflictDup 3 6 7 9)
theorem t207248_ok : checkTreeNode 12 85 15 [3,1,0,11,5,7,6,14,9,8,2] [] [] t207248 = true := by
  decide +kernel
def t207247 : CertTree := (.conflictDup 0 3 4 7)
theorem t207247_ok : checkTreeNode 12 85 15 [3,1,14,11,5,7,6,0,9,8,2] [] [] t207247 = true := by
  decide +kernel
def t207246 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207246_ok : checkTreeNode 12 85 15 [3,1,0,11,5,7,6,0,9,8,2] [14] [] t207246 = true := by
  decide +kernel
def t207245 : CertTree := (.conflictDup 5 8 8 10)
theorem t207245_ok : checkTreeNode 12 85 15 [3,1,0,11,5,7,6,9,14,8,2] [] [] t207245 = true := by
  decide +kernel
def t207244 : CertTree := (.conflictDup 1 3 6 8)
theorem t207244_ok : checkTreeNode 12 85 15 [3,1,14,11,5,7,6,9,0,8,2] [] [] t207244 = true := by
  decide +kernel
def t207243 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207243_ok : checkTreeNode 12 85 15 [3,1,0,11,5,7,6,9,0,8,2] [14] [] t207243 = true := by
  decide +kernel
def t207242 : CertTree := (.conflictDup 3 6 7 9)
theorem t207242_ok : checkTreeNode 12 85 15 [3,1,0,10,5,7,6,14,8,9,2] [] [] t207242 = true := by
  decide +kernel
def t207241 : CertTree := (.conflictDup 0 3 4 7)
theorem t207241_ok : checkTreeNode 12 85 15 [3,1,14,10,5,7,6,0,8,9,2] [] [] t207241 = true := by
  decide +kernel
def t207240 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207240_ok : checkTreeNode 12 85 15 [3,1,0,10,5,7,6,0,8,9,2] [14] [] t207240 = true := by
  decide +kernel
def t199628 : CertTree := (.conflictDup 4 6 6 8)
theorem t199628_ok : checkTreeNode 12 85 14 [3,1,10,0,5,13,6,12,8,7,2] [] [] t199628 = true := by
  decide +kernel
def t199627 : CertTree := (.conflictDup 1 5 7 11)
theorem t199627_ok : checkTreeNode 12 85 14 [3,1,10,13,5,0,6,12,8,7,2] [] [] t199627 = true := by
  decide +kernel
def t199626 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199626_ok : checkTreeNode 12 85 14 [3,1,10,0,5,0,6,12,8,7,2] [13] [] t199626 = true := by
  decide +kernel
def t199625 : CertTree := (.conflictDup 5 7 8 11)
theorem t199625_ok : checkTreeNode 12 85 14 [3,1,11,0,5,13,6,8,10,7,2] [] [] t199625 = true := by
  decide +kernel
def t199624 : CertTree := (.conflictDup 1 4 7 10)
theorem t199624_ok : checkTreeNode 12 85 14 [3,1,11,13,5,0,6,8,10,7,2] [] [] t199624 = true := by
  decide +kernel
def t199623 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199623_ok : checkTreeNode 12 85 14 [3,1,11,0,5,0,6,8,10,7,2] [13] [] t199623 = true := by
  decide +kernel
def t199622 : CertTree := (.conflictDup 1 4 7 10)
theorem t199622_ok : checkTreeNode 12 85 14 [3,1,13,12,5,10,6,8,11,7,2] [] [] t199622 = true := by
  decide +kernel
def t199621 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199621_ok : checkTreeNode 12 85 14 [3,1,0,12,5,10,6,8,11,7,2] [13] [] t199621 = true := by
  decide +kernel
def t199620 : CertTree := (.advance 5 7 t207255)
theorem t199620_ok : checkTreeNode 12 85 14 [3,1,0,12,5,8,6,10,11,7,2] [] [] t199620 = true := by
  dsimp only [t199620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207255_ok]
  decide +kernel
def t199619 : CertTree := (.branch false t207252 [(3,t207253),(5,t207254)])
theorem t199619_ok : checkTreeNode 12 85 14 [3,1,8,0,5,0,6,10,7,11,2] [] [] t199619 = true := by
  dsimp only [t199619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207252_ok,t207253_ok,t207254_ok]
  decide +kernel
def t199618 : CertTree := (.branch false t207249 [(3,t207250),(7,t207251)])
theorem t199618_ok : checkTreeNode 12 85 14 [3,1,8,0,5,10,6,0,7,11,2] [] [] t199618 = true := by
  dsimp only [t199618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207249_ok,t207250_ok,t207251_ok]
  decide +kernel
def t199617 : CertTree := (.conflictDup 4 6 9 11)
theorem t199617_ok : checkTreeNode 12 85 14 [3,1,8,0,5,10,6,11,7,13,2] [] [] t199617 = true := by
  decide +kernel
def t199616 : CertTree := (.conflictDup 3 5 7 9)
theorem t199616_ok : checkTreeNode 12 85 14 [3,1,8,13,5,10,6,11,7,0,2] [] [] t199616 = true := by
  decide +kernel
def t199615 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t199615_ok : checkTreeNode 12 85 14 [3,1,8,0,5,10,6,11,7,0,2] [13] [] t199615 = true := by
  decide +kernel
def t199614 : CertTree := (.branch false t207246 [(2,t207247),(7,t207248)])
theorem t199614_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,6,0,9,8,2] [] [] t199614 = true := by
  dsimp only [t199614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207246_ok,t207247_ok,t207248_ok]
  decide +kernel
def t199613 : CertTree := (.branch false t207243 [(2,t207244),(8,t207245)])
theorem t199613_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,6,9,0,8,2] [] [] t199613 = true := by
  dsimp only [t199613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207243_ok,t207244_ok,t207245_ok]
  decide +kernel
def t199612 : CertTree := (.branch false t207240 [(2,t207241),(7,t207242)])
theorem t199612_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,6,0,8,9,2] [] [] t199612 = true := by
  dsimp only [t199612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207240_ok,t207241_ok,t207242_ok]
  decide +kernel
def t182333 : CertTree := (.branch false t199626 [(3,t199627),(5,t199628)])
theorem t182333_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,6,12,8,7,2] [] [] t182333 = true := by
  dsimp only [t182333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199626_ok,t199627_ok,t199628_ok]
  decide +kernel
def t182332 : CertTree := (.conflictDup 4 6 8 11)
theorem t182332_ok : checkTreeNode 12 85 13 [3,1,10,0,5,12,6,0,8,7,2] [] [] t182332 = true := by
  decide +kernel
def t182331 : CertTree := (.conflictDup 3 5 8 11)
theorem t182331_ok : checkTreeNode 12 85 13 [3,1,10,12,5,0,6,0,8,7,2] [] [] t182331 = true := by
  decide +kernel
def t182330 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t182330_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,6,0,8,7,2] [12] [] t182330 = true := by
  decide +kernel
def t182329 : CertTree := (.conflictDup 4 6 8 10)
theorem t182329_ok : checkTreeNode 12 85 13 [3,1,0,11,5,12,6,8,10,7,2] [] [] t182329 = true := by
  decide +kernel
def t182328 : CertTree := (.conflictDup 0 4 7 11)
theorem t182328_ok : checkTreeNode 12 85 13 [3,1,12,11,5,0,6,8,10,7,2] [] [] t182328 = true := by
  decide +kernel
def t182327 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182327_ok : checkTreeNode 12 85 13 [3,1,0,11,5,0,6,8,10,7,2] [12] [] t182327 = true := by
  decide +kernel
def t182326 : CertTree := (.branch false t199623 [(3,t199624),(5,t199625)])
theorem t182326_ok : checkTreeNode 12 85 13 [3,1,11,0,5,0,6,8,10,7,2] [] [] t182326 = true := by
  dsimp only [t182326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199623_ok,t199624_ok,t199625_ok]
  decide +kernel
def t182325 : CertTree := (.branch false t199621 [(2,t199622)])
theorem t182325_ok : checkTreeNode 12 85 13 [3,1,0,12,5,10,6,8,11,7,2] [] [] t182325 = true := by
  dsimp only [t182325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199621_ok,t199622_ok]
  decide +kernel
def t182324 : CertTree := (.conflictDup 0 3 5 7)
theorem t182324_ok : checkTreeNode 12 85 13 [3,1,12,0,5,10,6,8,11,7,2] [] [] t182324 = true := by
  decide +kernel
def t182323 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182323_ok : checkTreeNode 12 85 13 [3,1,0,0,5,10,6,8,11,7,2] [12] [] t182323 = true := by
  decide +kernel
def t182322 : CertTree := (.conflictDup 5 7 8 10)
theorem t182322_ok : checkTreeNode 12 85 13 [3,1,0,10,5,12,6,8,11,7,2] [] [] t182322 = true := by
  decide +kernel
def t182321 : CertTree := (.conflictDup 1 5 7 11)
theorem t182321_ok : checkTreeNode 12 85 13 [3,1,12,10,5,0,6,8,11,7,2] [] [] t182321 = true := by
  decide +kernel
def t182320 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182320_ok : checkTreeNode 12 85 13 [3,1,0,10,5,0,6,8,11,7,2] [12] [] t182320 = true := by
  decide +kernel
def t182319 : CertTree := (.conflictDup 3 6 6 9)
theorem t182319_ok : checkTreeNode 12 85 13 [3,1,0,10,5,11,6,8,12,7,2] [] [] t182319 = true := by
  decide +kernel
def t182318 : CertTree := (.conflictDup 2 4 4 7)
theorem t182318_ok : checkTreeNode 12 85 13 [3,1,12,10,5,11,6,8,0,7,2] [] [] t182318 = true := by
  decide +kernel
def t182317 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182317_ok : checkTreeNode 12 85 13 [3,1,0,10,5,11,6,8,0,7,2] [12] [] t182317 = true := by
  decide +kernel
def t182316 : CertTree := (.advance 4 6 t199620)
theorem t182316_ok : checkTreeNode 12 85 13 [3,1,0,12,5,8,6,10,11,7,2] [] [] t182316 = true := by
  dsimp only [t182316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199620_ok]
  decide +kernel
def t182315 : CertTree := (.conflictDup 0 3 6 8)
theorem t182315_ok : checkTreeNode 12 85 13 [3,1,12,0,5,8,6,10,11,7,2] [] [] t182315 = true := by
  decide +kernel
def t182314 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182314_ok : checkTreeNode 12 85 13 [3,1,0,0,5,8,6,10,11,7,2] [12] [] t182314 = true := by
  decide +kernel
def t182313 : CertTree := (.conflictDup 6 8 8 10)
theorem t182313_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,6,12,11,7,2] [] [] t182313 = true := by
  decide +kernel
def t182312 : CertTree := (.conflictDup 1 3 4 6)
theorem t182312_ok : checkTreeNode 12 85 13 [3,1,12,10,5,8,6,0,11,7,2] [] [] t182312 = true := by
  decide +kernel
def t182311 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182311_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,6,0,11,7,2] [12] [] t182311 = true := by
  decide +kernel
def t182310 : CertTree := (.conflictDup 4 7 8 10)
theorem t182310_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,6,11,12,7,2] [] [] t182310 = true := by
  decide +kernel
def t182309 : CertTree := (.conflictDup 1 3 4 6)
theorem t182309_ok : checkTreeNode 12 85 13 [3,1,12,10,5,8,6,11,0,7,2] [] [] t182309 = true := by
  decide +kernel
def t182308 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182308_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,6,11,0,7,2] [12] [] t182308 = true := by
  decide +kernel
def t182307 : CertTree := (.conflictDup 5 7 8 10)
theorem t182307_ok : checkTreeNode 12 85 13 [3,1,0,8,5,12,6,10,11,7,2] [] [] t182307 = true := by
  decide +kernel
def t182306 : CertTree := (.conflictDup 2 4 8 11)
theorem t182306_ok : checkTreeNode 12 85 13 [3,1,12,8,5,0,6,10,11,7,2] [] [] t182306 = true := by
  decide +kernel
def t182305 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182305_ok : checkTreeNode 12 85 13 [3,1,0,8,5,0,6,10,11,7,2] [12] [] t182305 = true := by
  decide +kernel
def t182304 : CertTree := (.conflictDup 6 8 8 10)
theorem t182304_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,6,12,11,7,2] [] [] t182304 = true := by
  decide +kernel
def t182303 : CertTree := (.conflictDup 2 4 8 11)
theorem t182303_ok : checkTreeNode 12 85 13 [3,1,12,8,5,10,6,0,11,7,2] [] [] t182303 = true := by
  decide +kernel
def t182302 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182302_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,6,0,11,7,2] [12] [] t182302 = true := by
  decide +kernel
def t182301 : CertTree := (.conflictDup 4 7 8 11)
theorem t182301_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,6,11,12,7,2] [] [] t182301 = true := by
  decide +kernel
def t182300 : CertTree := (.conflictDup 0 3 5 7)
theorem t182300_ok : checkTreeNode 12 85 13 [3,1,12,8,5,10,6,11,0,7,2] [] [] t182300 = true := by
  decide +kernel
def t182299 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182299_ok : checkTreeNode 12 85 13 [3,1,0,8,5,10,6,11,0,7,2] [12] [] t182299 = true := by
  decide +kernel
def t182298 : CertTree := (.conflictDup 6 8 8 11)
theorem t182298_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,6,12,7,9,2] [] [] t182298 = true := by
  decide +kernel
def t182297 : CertTree := (.conflictDup 0 3 8 10)
theorem t182297_ok : checkTreeNode 12 85 13 [3,1,12,10,5,8,6,0,7,9,2] [] [] t182297 = true := by
  decide +kernel
def t182296 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182296_ok : checkTreeNode 12 85 13 [3,1,0,10,5,8,6,0,7,9,2] [12] [] t182296 = true := by
  decide +kernel
def t182295 : CertTree := (.advance 9 11 t199619)
theorem t182295_ok : checkTreeNode 12 85 13 [3,1,8,0,5,0,6,10,7,11,2] [] [] t182295 = true := by
  dsimp only [t182295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199619_ok]
  decide +kernel
def t182294 : CertTree := (.advance 9 11 t199618)
theorem t182294_ok : checkTreeNode 12 85 13 [3,1,8,0,5,10,6,0,7,11,2] [] [] t182294 = true := by
  dsimp only [t182294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199618_ok]
  decide +kernel
def t182293 : CertTree := (.branch false t199615 [(3,t199616),(9,t199617)])
theorem t182293_ok : checkTreeNode 12 85 13 [3,1,8,0,5,10,6,11,7,0,2] [] [] t182293 = true := by
  dsimp only [t182293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199615_ok,t199616_ok,t199617_ok]
  decide +kernel
def t182292 : CertTree := (.conflictDup 5 8 8 11)
theorem t182292_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,6,7,12,8,2] [] [] t182292 = true := by
  decide +kernel
def t182291 : CertTree := (.conflictDup 1 3 6 8)
theorem t182291_ok : checkTreeNode 12 85 13 [3,1,12,11,5,9,6,7,0,8,2] [] [] t182291 = true := by
  decide +kernel
def t182290 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182290_ok : checkTreeNode 12 85 13 [3,1,0,11,5,9,6,7,0,8,2] [12] [] t182290 = true := by
  decide +kernel
def t182289 : CertTree := (.conflictDup 4 7 8 11)
theorem t182289_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,6,7,12,8,2] [] [] t182289 = true := by
  decide +kernel
def t182288 : CertTree := (.conflictDup 1 3 6 8)
theorem t182288_ok : checkTreeNode 12 85 13 [3,1,12,9,5,11,6,7,0,8,2] [] [] t182288 = true := by
  decide +kernel
def t182287 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182287_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,6,7,0,8,2] [12] [] t182287 = true := by
  decide +kernel
def t182286 : CertTree := (.advance 5 7 t199614)
theorem t182286_ok : checkTreeNode 12 85 13 [3,1,0,11,5,7,6,0,9,8,2] [] [] t182286 = true := by
  dsimp only [t182286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199614_ok]
  decide +kernel
def t182285 : CertTree := (.advance 5 7 t199613)
theorem t182285_ok : checkTreeNode 12 85 13 [3,1,0,11,5,7,6,9,0,8,2] [] [] t182285 = true := by
  dsimp only [t182285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199613_ok]
  decide +kernel
def t182284 : CertTree := (.advance 5 7 t199612)
theorem t182284_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,6,0,8,9,2] [] [] t182284 = true := by
  dsimp only [t182284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199612_ok]
  decide +kernel
def t151904 : CertTree := (.conflictDup 5 7 8 11)
theorem t151904_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,6,10,8,7,2] [] [] t151904 = true := by
  decide +kernel
def t151903 : CertTree := (.conflictDup 3 5 6 8)
theorem t151903_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,6,10,8,7,2] [] [] t151903 = true := by
  decide +kernel
def t151902 : CertTree := (.conflictDup 0 3 8 10)
theorem t151902_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,6,10,8,7,2] [] [] t151902 = true := by
  decide +kernel
def t151901 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151901_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,6,10,8,7,2] [11] [] t151901 = true := by
  decide +kernel
def t151900 : CertTree := (.branch false t182330 [(3,t182331),(5,t182332),(7,t182333)])
theorem t151900_ok : checkTreeNode 12 85 12 [3,1,10,0,5,0,6,0,8,7,2] [] [] t151900 = true := by
  dsimp only [t151900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182330_ok,t182331_ok,t182332_ok,t182333_ok]
  decide +kernel
def t151899 : CertTree := (.conflictDup 5 7 8 10)
theorem t151899_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,6,8,10,7,2] [] [] t151899 = true := by
  decide +kernel
def t151898 : CertTree := (.branch false t182327 [(2,t182328),(5,t182329)])
theorem t151898_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,6,8,10,7,2] [] [] t151898 = true := by
  dsimp only [t151898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182327_ok,t182328_ok,t182329_ok]
  decide +kernel
def t151897 : CertTree := (.advance 1 3 t182326)
theorem t151897_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,6,8,10,7,2] [] [] t151897 = true := by
  dsimp only [t151897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182326_ok]
  decide +kernel
def t151896 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151896_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,6,8,10,7,2] [11] [] t151896 = true := by
  decide +kernel
def t151895 : CertTree := (.branch false t182323 [(2,t182324),(3,t182325)])
theorem t151895_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,6,8,11,7,2] [] [] t151895 = true := by
  dsimp only [t151895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182323_ok,t182324_ok,t182325_ok]
  decide +kernel
def t151894 : CertTree := (.conflictDup 3 5 5 7)
theorem t151894_ok : checkTreeNode 12 85 12 [3,1,0,11,5,10,6,8,0,7,2] [] [] t151894 = true := by
  decide +kernel
def t151893 : CertTree := (.conflictDup 0 3 4 6)
theorem t151893_ok : checkTreeNode 12 85 12 [3,1,11,0,5,10,6,8,0,7,2] [] [] t151893 = true := by
  decide +kernel
def t151892 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151892_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,6,8,0,7,2] [11] [] t151892 = true := by
  decide +kernel
def t151891 : CertTree := (.branch false t182320 [(2,t182321),(5,t182322)])
theorem t151891_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,6,8,11,7,2] [] [] t151891 = true := by
  dsimp only [t151891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182320_ok,t182321_ok,t182322_ok]
  decide +kernel
def t151890 : CertTree := (.branch false t182317 [(2,t182318),(8,t182319)])
theorem t151890_ok : checkTreeNode 12 85 12 [3,1,0,10,5,11,6,8,0,7,2] [] [] t151890 = true := by
  dsimp only [t151890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182317_ok,t182318_ok,t182319_ok]
  decide +kernel
def t151889 : CertTree := (.conflictDup 0 3 3 5)
theorem t151889_ok : checkTreeNode 12 85 12 [3,1,11,10,5,0,6,8,0,7,2] [] [] t151889 = true := by
  decide +kernel
def t151888 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151888_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,6,8,0,7,2] [11] [] t151888 = true := by
  decide +kernel
def t151887 : CertTree := (.branch false t182314 [(2,t182315),(3,t182316)])
theorem t151887_ok : checkTreeNode 12 85 12 [3,1,0,0,5,8,6,10,11,7,2] [] [] t151887 = true := by
  dsimp only [t151887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182314_ok,t182315_ok,t182316_ok]
  decide +kernel
def t151886 : CertTree := (.conflictDup 3 5 6 8)
theorem t151886_ok : checkTreeNode 12 85 12 [3,1,0,11,5,8,6,10,0,7,2] [] [] t151886 = true := by
  decide +kernel
def t151885 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t151885_ok : checkTreeNode 12 85 12 [3,1,11,0,5,8,6,10,0,7,2] [] [] t151885 = true := by
  decide +kernel
def t151884 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151884_ok : checkTreeNode 12 85 12 [3,1,0,0,5,8,6,10,0,7,2] [11] [] t151884 = true := by
  decide +kernel
def t151883 : CertTree := (.branch false t182311 [(2,t182312),(7,t182313)])
theorem t151883_ok : checkTreeNode 12 85 12 [3,1,0,10,5,8,6,0,11,7,2] [] [] t151883 = true := by
  dsimp only [t151883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182311_ok,t182312_ok,t182313_ok]
  decide +kernel
def t151882 : CertTree := (.branch false t182308 [(2,t182309),(8,t182310)])
theorem t151882_ok : checkTreeNode 12 85 12 [3,1,0,10,5,8,6,11,0,7,2] [] [] t151882 = true := by
  dsimp only [t151882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182308_ok,t182309_ok,t182310_ok]
  decide +kernel
def t151881 : CertTree := (.conflictDup 0 3 3 5)
theorem t151881_ok : checkTreeNode 12 85 12 [3,1,11,10,5,8,6,0,0,7,2] [] [] t151881 = true := by
  decide +kernel
def t151880 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151880_ok : checkTreeNode 12 85 12 [3,1,0,10,5,8,6,0,0,7,2] [11] [] t151880 = true := by
  decide +kernel
def t151879 : CertTree := (.conflictDup 6 8 8 10)
theorem t151879_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,6,11,10,7,2] [] [] t151879 = true := by
  decide +kernel
def t151878 : CertTree := (.conflictDup 5 7 8 10)
theorem t151878_ok : checkTreeNode 12 85 12 [3,1,0,8,5,11,6,0,10,7,2] [] [] t151878 = true := by
  decide +kernel
def t151877 : CertTree := (.conflictDup 2 4 8 11)
theorem t151877_ok : checkTreeNode 12 85 12 [3,1,11,8,5,0,6,0,10,7,2] [] [] t151877 = true := by
  decide +kernel
def t151876 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151876_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,6,0,10,7,2] [11] [] t151876 = true := by
  decide +kernel
def t151875 : CertTree := (.branch false t182305 [(2,t182306),(5,t182307)])
theorem t151875_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,6,10,11,7,2] [] [] t151875 = true := by
  dsimp only [t151875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182305_ok,t182306_ok,t182307_ok]
  decide +kernel
def t151874 : CertTree := (.conflictDup 4 6 6 8)
theorem t151874_ok : checkTreeNode 12 85 12 [3,1,0,8,5,11,6,10,0,7,2] [] [] t151874 = true := by
  decide +kernel
def t151873 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t151873_ok : checkTreeNode 12 85 12 [3,1,11,8,5,0,6,10,0,7,2] [] [] t151873 = true := by
  decide +kernel
def t151872 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151872_ok : checkTreeNode 12 85 12 [3,1,0,8,5,0,6,10,0,7,2] [11] [] t151872 = true := by
  decide +kernel
def t151871 : CertTree := (.branch false t182302 [(2,t182303),(7,t182304)])
theorem t151871_ok : checkTreeNode 12 85 12 [3,1,0,8,5,10,6,0,11,7,2] [] [] t151871 = true := by
  dsimp only [t151871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182302_ok,t182303_ok,t182304_ok]
  decide +kernel
def t151870 : CertTree := (.branch false t182299 [(2,t182300),(8,t182301)])
theorem t151870_ok : checkTreeNode 12 85 12 [3,1,0,8,5,10,6,11,0,7,2] [] [] t151870 = true := by
  dsimp only [t151870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182299_ok,t182300_ok,t182301_ok]
  decide +kernel
def t151869 : CertTree := (.conflictDup 0 3 4 6)
theorem t151869_ok : checkTreeNode 12 85 12 [3,1,11,8,5,10,6,0,0,7,2] [] [] t151869 = true := by
  decide +kernel
def t151868 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151868_ok : checkTreeNode 12 85 12 [3,1,0,8,5,10,6,0,0,7,2] [11] [] t151868 = true := by
  decide +kernel
def t151867 : CertTree := (.conflictDup 6 8 8 11)
theorem t151867_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,6,11,7,8,2] [] [] t151867 = true := by
  decide +kernel
def t151866 : CertTree := (.conflictDup 5 7 8 11)
theorem t151866_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,6,0,7,8,2] [] [] t151866 = true := by
  decide +kernel
def t151865 : CertTree := (.conflictDup 0 3 8 10)
theorem t151865_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,6,0,7,8,2] [] [] t151865 = true := by
  decide +kernel
def t151864 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151864_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,6,0,7,8,2] [11] [] t151864 = true := by
  decide +kernel
def t151863 : CertTree := (.branch false t182296 [(2,t182297),(7,t182298)])
theorem t151863_ok : checkTreeNode 12 85 12 [3,1,0,10,5,8,6,0,7,9,2] [] [] t151863 = true := by
  dsimp only [t151863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182296_ok,t182297_ok,t182298_ok]
  decide +kernel
def t151862 : CertTree := (.conflictDup 6 8 8 10)
theorem t151862_ok : checkTreeNode 12 85 12 [3,1,0,8,5,9,6,11,7,10,2] [] [] t151862 = true := by
  decide +kernel
def t151861 : CertTree := (.conflictDup 1 3 9 11)
theorem t151861_ok : checkTreeNode 12 85 12 [3,1,11,8,5,9,6,0,7,10,2] [] [] t151861 = true := by
  decide +kernel
def t151860 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t151860_ok : checkTreeNode 12 85 12 [3,1,0,8,5,9,6,0,7,10,2] [11] [] t151860 = true := by
  decide +kernel
def t151859 : CertTree := (.advance 0 3 t182295)
theorem t151859_ok : checkTreeNode 12 85 12 [3,1,8,0,5,0,6,10,7,11,2] [] [] t151859 = true := by
  dsimp only [t151859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182295_ok]
  decide +kernel
def t151858 : CertTree := (.conflictDup 5 7 7 9)
theorem t151858_ok : checkTreeNode 12 85 12 [3,1,8,0,5,11,6,10,7,0,2] [] [] t151858 = true := by
  decide +kernel
def t151857 : CertTree := (.conflictDup 0 4 6 9)
theorem t151857_ok : checkTreeNode 12 85 12 [3,1,8,11,5,0,6,10,7,0,2] [] [] t151857 = true := by
  decide +kernel
def t151856 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t151856_ok : checkTreeNode 12 85 12 [3,1,8,0,5,0,6,10,7,0,2] [11] [] t151856 = true := by
  decide +kernel
def t151855 : CertTree := (.advance 0 3 t182294)
theorem t151855_ok : checkTreeNode 12 85 12 [3,1,8,0,5,10,6,0,7,11,2] [] [] t151855 = true := by
  dsimp only [t151855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182294_ok]
  decide +kernel
def t151854 : CertTree := (.advance 0 3 t182293)
theorem t151854_ok : checkTreeNode 12 85 12 [3,1,8,0,5,10,6,11,7,0,2] [] [] t151854 = true := by
  dsimp only [t151854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182293_ok]
  decide +kernel
def t151853 : CertTree := (.conflictDup 3 5 5 7)
theorem t151853_ok : checkTreeNode 12 85 12 [3,1,8,11,5,10,6,0,7,0,2] [] [] t151853 = true := by
  decide +kernel
def t151852 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t151852_ok : checkTreeNode 12 85 12 [3,1,8,0,5,10,6,0,7,0,2] [11] [] t151852 = true := by
  decide +kernel
def t151851 : CertTree := (.conflictDup 5 7 8 10)
theorem t151851_ok : checkTreeNode 12 85 12 [3,1,0,0,5,11,6,7,9,8,2] [] [] t151851 = true := by
  decide +kernel
def t151850 : CertTree := (.conflictDup 3 5 7 9)
theorem t151850_ok : checkTreeNode 12 85 12 [3,1,0,11,5,0,6,7,9,8,2] [] [] t151850 = true := by
  decide +kernel
def t151849 : CertTree := (.dual 9999 [(833,p 0x44831458a41852082902),(1667,p 0x3c63142908)] [])
theorem t151849_ok : checkTreeNode 12 85 12 [3,1,11,0,5,0,6,7,9,8,2] [] [] t151849 = true := by
  decide +kernel
def t151848 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t151848_ok : checkTreeNode 12 85 12 [3,1,0,0,5,0,6,7,9,8,2] [11] [] t151848 = true := by
  decide +kernel
def t151847 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t151847_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,6,7,11,8,2] [] [] t151847 = true := by
  decide +kernel
def t151846 : CertTree := (.branch false t182290 [(2,t182291),(8,t182292)])
theorem t151846_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,6,7,0,8,2] [] [] t151846 = true := by
  dsimp only [t151846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182290_ok,t182291_ok,t182292_ok]
  decide +kernel
def t151845 : CertTree := (.conflictDup 0 3 5 7)
theorem t151845_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,6,7,0,8,2] [] [] t151845 = true := by
  decide +kernel
def t151844 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151844_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,6,7,0,8,2] [11] [] t151844 = true := by
  decide +kernel
def t151843 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t151843_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,6,7,11,8,2] [] [] t151843 = true := by
  decide +kernel
def t151842 : CertTree := (.branch false t182287 [(2,t182288),(8,t182289)])
theorem t151842_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,6,7,0,8,2] [] [] t151842 = true := by
  dsimp only [t151842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182287_ok,t182288_ok,t182289_ok]
  decide +kernel
def t151841 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t151841_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,6,7,0,8,2] [] [] t151841 = true := by
  decide +kernel
def t151840 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151840_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,6,7,0,8,2] [11] [] t151840 = true := by
  decide +kernel
def t151839 : CertTree := (.conflictDup 6 8 8 10)
theorem t151839_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,6,11,9,8,2] [] [] t151839 = true := by
  decide +kernel
def t151838 : CertTree := (.advance 4 6 t182286)
theorem t151838_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,6,0,9,8,2] [] [] t151838 = true := by
  dsimp only [t151838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182286_ok]
  decide +kernel
def t151837 : CertTree := (.conflictDup 1 3 4 6)
theorem t151837_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,6,0,9,8,2] [] [] t151837 = true := by
  decide +kernel
def t151836 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t151836_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,6,0,9,8,2] [11] [] t151836 = true := by
  decide +kernel
def t151835 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t151835_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,6,9,11,8,2] [] [] t151835 = true := by
  decide +kernel
def t151834 : CertTree := (.advance 4 6 t182285)
theorem t151834_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,6,9,0,8,2] [] [] t151834 = true := by
  dsimp only [t151834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182285_ok]
  decide +kernel
def t151833 : CertTree := (.conflictDup 0 3 6 8)
theorem t151833_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,6,9,0,8,2] [] [] t151833 = true := by
  decide +kernel
def t151832 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151832_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,6,9,0,8,2] [11] [] t151832 = true := by
  decide +kernel
def t151831 : CertTree := (.conflictDup 3 6 8 11)
theorem t151831_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,6,0,11,8,2] [] [] t151831 = true := by
  decide +kernel
def t151830 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a3c718830c2),(1429,p 0x4a52)] [])
theorem t151830_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,6,11,0,8,2] [] [] t151830 = true := by
  decide +kernel
def t151829 : CertTree := (.conflictDup 1 3 4 6)
theorem t151829_ok : checkTreeNode 12 85 12 [3,1,11,9,5,7,6,0,0,8,2] [] [] t151829 = true := by
  decide +kernel
def t151828 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151828_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,6,0,0,8,2] [11] [] t151828 = true := by
  decide +kernel
def t151827 : CertTree := (.advance 4 6 t182284)
theorem t151827_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,6,0,8,9,2] [] [] t151827 = true := by
  dsimp only [t151827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182284_ok]
  decide +kernel
def t112224 : CertTree := (.branch false t151901 [(2,t151902),(3,t151903),(5,t151904)])
theorem t112224_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,6,10,8,7,2] [] [] t112224 = true := by
  dsimp only [t112224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151901_ok,t151902_ok,t151903_ok,t151904_ok]
  decide +kernel
def t112223 : CertTree := (.conflictDup 4 6 8 10)
theorem t112223_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,6,0,8,7,2] [] [] t112223 = true := by
  decide +kernel
def t112222 : CertTree := (.conflictDup 3 5 8 10)
theorem t112222_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,6,0,8,7,2] [] [] t112222 = true := by
  decide +kernel
def t112221 : CertTree := (.advance 1 3 t151900)
theorem t112221_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,6,0,8,7,2] [] [] t112221 = true := by
  dsimp only [t112221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151900_ok]
  decide +kernel
def t112220 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t112220_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,6,0,8,7,2] [10] [] t112220 = true := by
  decide +kernel
def t112219 : CertTree := (.branch false t151896 [(2,t151897),(3,t151898),(5,t151899)])
theorem t112219_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,6,8,10,7,2] [] [] t112219 = true := by
  dsimp only [t112219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151896_ok,t151897_ok,t151898_ok,t151899_ok]
  decide +kernel
def t112218 : CertTree := (.branch false t151892 [(2,t151893),(3,t151894),(8,t151895)])
theorem t112218_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,6,8,0,7,2] [] [] t112218 = true := by
  dsimp only [t112218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151892_ok,t151893_ok,t151894_ok,t151895_ok]
  decide +kernel
def t112217 : CertTree := (.branch false t151888 [(2,t151889),(5,t151890),(8,t151891)])
theorem t112217_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,6,8,0,7,2] [] [] t112217 = true := by
  dsimp only [t112217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151888_ok,t151889_ok,t151890_ok,t151891_ok]
  decide +kernel
def t112216 : CertTree := (.conflictDup 0 3 6 8)
theorem t112216_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,6,8,0,7,2] [] [] t112216 = true := by
  decide +kernel
def t112215 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112215_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,6,8,0,7,2] [10] [] t112215 = true := by
  decide +kernel
def t112214 : CertTree := (.conflictDup 4 7 8 11)
theorem t112214_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,6,0,10,7,2] [] [] t112214 = true := by
  decide +kernel
def t112213 : CertTree := (.branch false t151884 [(2,t151885),(3,t151886),(8,t151887)])
theorem t112213_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,6,10,0,7,2] [] [] t112213 = true := by
  dsimp only [t112213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151884_ok,t151885_ok,t151886_ok,t151887_ok]
  decide +kernel
def t112212 : CertTree := (.branch false t151880 [(2,t151881),(7,t151882),(8,t151883)])
theorem t112212_ok : checkTreeNode 12 85 11 [3,1,0,10,5,8,6,0,0,7,2] [] [] t112212 = true := by
  dsimp only [t112212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151880_ok,t151881_ok,t151882_ok,t151883_ok]
  decide +kernel
def t112211 : CertTree := (.conflictDup 0 3 5 7)
theorem t112211_ok : checkTreeNode 12 85 11 [3,1,10,0,5,8,6,0,0,7,2] [] [] t112211 = true := by
  decide +kernel
def t112210 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112210_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,6,0,0,7,2] [10] [] t112210 = true := by
  decide +kernel
def t112209 : CertTree := (.branch false t151876 [(2,t151877),(5,t151878),(7,t151879)])
theorem t112209_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,6,0,10,7,2] [] [] t112209 = true := by
  dsimp only [t112209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151876_ok,t151877_ok,t151878_ok,t151879_ok]
  decide +kernel
def t112208 : CertTree := (.branch false t151872 [(2,t151873),(5,t151874),(8,t151875)])
theorem t112208_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,6,10,0,7,2] [] [] t112208 = true := by
  dsimp only [t112208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151872_ok,t151873_ok,t151874_ok,t151875_ok]
  decide +kernel
def t112207 : CertTree := (.branch false t151868 [(2,t151869),(7,t151870),(8,t151871)])
theorem t112207_ok : checkTreeNode 12 85 11 [3,1,0,8,5,10,6,0,0,7,2] [] [] t112207 = true := by
  dsimp only [t112207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151868_ok,t151869_ok,t151870_ok,t151871_ok]
  decide +kernel
def t112206 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t112206_ok : checkTreeNode 12 85 11 [3,1,10,8,5,0,6,0,0,7,2] [] [] t112206 = true := by
  decide +kernel
def t112205 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112205_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,6,0,0,7,2] [10] [] t112205 = true := by
  decide +kernel
def t112204 : CertTree := (.branch false t151864 [(2,t151865),(5,t151866),(7,t151867)])
theorem t112204_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,6,0,7,8,2] [] [] t112204 = true := by
  dsimp only [t112204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151864_ok,t151865_ok,t151866_ok,t151867_ok]
  decide +kernel
def t112203 : CertTree := (.conflictDup 5 7 8 10)
theorem t112203_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,6,8,7,9,2] [] [] t112203 = true := by
  decide +kernel
def t112202 : CertTree := (.conflictDup 3 5 7 9)
theorem t112202_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,6,8,7,9,2] [] [] t112202 = true := by
  decide +kernel
def t112201 : CertTree := (.conflictDup 1 3 9 11)
theorem t112201_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,6,8,7,9,2] [] [] t112201 = true := by
  decide +kernel
def t112200 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112200_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,6,8,7,9,2] [10] [] t112200 = true := by
  decide +kernel
def t112199 : CertTree := (.conflictDup 6 8 8 10)
theorem t112199_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,6,10,7,9,2] [] [] t112199 = true := by
  decide +kernel
def t112198 : CertTree := (.advance 9 11 t151863)
theorem t112198_ok : checkTreeNode 12 85 11 [3,1,0,10,5,8,6,0,7,9,2] [] [] t112198 = true := by
  dsimp only [t112198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151863_ok]
  decide +kernel
def t112197 : CertTree := (.conflictDup 1 3 9 11)
theorem t112197_ok : checkTreeNode 12 85 11 [3,1,10,0,5,8,6,0,7,9,2] [] [] t112197 = true := by
  decide +kernel
def t112196 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112196_ok : checkTreeNode 12 85 11 [3,1,0,0,5,8,6,0,7,9,2] [10] [] t112196 = true := by
  decide +kernel
def t112195 : CertTree := (.conflictDup 6 8 8 10)
theorem t112195_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,6,10,7,9,2] [] [] t112195 = true := by
  decide +kernel
def t112194 : CertTree := (.conflictDup 5 7 8 10)
theorem t112194_ok : checkTreeNode 12 85 11 [3,1,0,8,5,10,6,0,7,9,2] [] [] t112194 = true := by
  decide +kernel
def t112193 : CertTree := (.conflictDup 1 3 9 11)
theorem t112193_ok : checkTreeNode 12 85 11 [3,1,10,8,5,0,6,0,7,9,2] [] [] t112193 = true := by
  decide +kernel
def t112192 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112192_ok : checkTreeNode 12 85 11 [3,1,0,8,5,0,6,0,7,9,2] [10] [] t112192 = true := by
  decide +kernel
def t112191 : CertTree := (.branch false t151860 [(2,t151861),(7,t151862)])
theorem t112191_ok : checkTreeNode 12 85 11 [3,1,0,8,5,9,6,0,7,10,2] [] [] t112191 = true := by
  dsimp only [t112191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151860_ok,t151861_ok,t151862_ok]
  decide +kernel
def t112190 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112190_ok : checkTreeNode 12 85 11 [3,1,0,8,5,9,6,10,7,0,2] [] [] t112190 = true := by
  decide +kernel
def t112189 : CertTree := (.conflictDup 0 3 4 6)
theorem t112189_ok : checkTreeNode 12 85 11 [3,1,10,8,5,9,6,0,7,0,2] [] [] t112189 = true := by
  decide +kernel
def t112188 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112188_ok : checkTreeNode 12 85 11 [3,1,0,8,5,9,6,0,7,0,2] [10] [] t112188 = true := by
  decide +kernel
def t112187 : CertTree := (.conflictDup 0 3 9 11)
theorem t112187_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,6,0,7,10,2] [] [] t112187 = true := by
  decide +kernel
def t112186 : CertTree := (.branch false t151856 [(3,t151857),(5,t151858),(9,t151859)])
theorem t112186_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,6,10,7,0,2] [] [] t112186 = true := by
  dsimp only [t112186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151856_ok,t151857_ok,t151858_ok,t151859_ok]
  decide +kernel
def t112185 : CertTree := (.branch false t151852 [(3,t151853),(7,t151854),(9,t151855)])
theorem t112185_ok : checkTreeNode 12 85 11 [3,1,8,0,5,10,6,0,7,0,2] [] [] t112185 = true := by
  dsimp only [t112185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151852_ok,t151853_ok,t151854_ok,t151855_ok]
  decide +kernel
def t112184 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t112184_ok : checkTreeNode 12 85 11 [3,1,8,10,5,0,6,0,7,0,2] [] [] t112184 = true := by
  decide +kernel
def t112183 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t112183_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,6,0,7,0,2] [10] [] t112183 = true := by
  decide +kernel
def t112182 : CertTree := (.branch false t151848 [(2,t151849),(3,t151850),(5,t151851)])
theorem t112182_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,6,7,9,8,2] [] [] t112182 = true := by
  dsimp only [t112182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151848_ok,t151849_ok,t151850_ok,t151851_ok]
  decide +kernel
def t112181 : CertTree := (.branch false t151844 [(2,t151845),(3,t151846),(8,t151847)])
theorem t112181_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,6,7,0,8,2] [] [] t112181 = true := by
  dsimp only [t112181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151844_ok,t151845_ok,t151846_ok,t151847_ok]
  decide +kernel
def t112180 : CertTree := (.branch false t151840 [(2,t151841),(5,t151842),(8,t151843)])
theorem t112180_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,6,7,0,8,2] [] [] t112180 = true := by
  dsimp only [t112180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151840_ok,t151841_ok,t151842_ok,t151843_ok]
  decide +kernel
def t112179 : CertTree := (.conflictDup 0 3 9 11)
theorem t112179_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,6,7,0,10,2] [] [] t112179 = true := by
  decide +kernel
def t112178 : CertTree := (.dual 9999 [(1071,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x5a943c63142108),(357,p 0xb528318c)] [])
theorem t112178_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,6,7,10,0,2] [] [] t112178 = true := by
  decide +kernel
def t112177 : CertTree := (.dual 3335 [(139,p 0xbae5a502d2712930949488e41872083102),(1111,p 0x5c94a42108)] [])
theorem t112177_ok : checkTreeNode 12 85 11 [3,1,8,0,5,10,6,7,0,0,2] [] [] t112177 = true := by
  decide +kernel
def t112176 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t112176_ok : checkTreeNode 12 85 11 [3,1,8,10,5,0,6,7,0,0,2] [] [] t112176 = true := by
  decide +kernel
def t112175 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t112175_ok : checkTreeNode 12 85 11 [3,1,8,0,5,0,6,7,0,0,2] [10] [] t112175 = true := by
  decide +kernel
def t112174 : CertTree := (.branch false t151836 [(2,t151837),(3,t151838),(7,t151839)])
theorem t112174_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,6,0,9,8,2] [] [] t112174 = true := by
  dsimp only [t112174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151836_ok,t151837_ok,t151838_ok,t151839_ok]
  decide +kernel
def t112173 : CertTree := (.branch false t151832 [(2,t151833),(3,t151834),(8,t151835)])
theorem t112173_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,6,9,0,8,2] [] [] t112173 = true := by
  dsimp only [t112173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151832_ok,t151833_ok,t151834_ok,t151835_ok]
  decide +kernel
def t112172 : CertTree := (.branch false t151828 [(2,t151829),(7,t151830),(8,t151831)])
theorem t112172_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,6,0,0,8,2] [] [] t112172 = true := by
  dsimp only [t112172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151828_ok,t151829_ok,t151830_ok,t151831_ok]
  decide +kernel
def t112171 : CertTree := (.conflictDup 4 7 7 9)
theorem t112171_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,6,10,8,9,2] [] [] t112171 = true := by
  decide +kernel
def t112170 : CertTree := (.advance 9 11 t151827)
theorem t112170_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,6,0,8,9,2] [] [] t112170 = true := by
  dsimp only [t112170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151827_ok]
  decide +kernel
def t112169 : CertTree := (.conflictDup 1 3 9 11)
theorem t112169_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,6,0,8,9,2] [] [] t112169 = true := by
  decide +kernel
def t112168 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112168_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,6,0,8,9,2] [10] [] t112168 = true := by
  decide +kernel
def t112167 : CertTree := (.conflictDup 4 6 9 11)
theorem t112167_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,6,0,8,10,2] [] [] t112167 = true := by
  decide +kernel
def t112166 : CertTree := (.conflictDup 4 7 7 9)
theorem t112166_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,6,10,8,0,2] [] [] t112166 = true := by
  decide +kernel
def t112165 : CertTree := (.conflictDup 0 3 3 5)
theorem t112165_ok : checkTreeNode 12 85 11 [3,1,10,9,5,7,6,0,8,0,2] [] [] t112165 = true := by
  decide +kernel
def t112164 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112164_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,6,0,8,0,2] [10] [] t112164 = true := by
  decide +kernel
def t112163 : CertTree := (.conflictDup 5 8 8 11)
theorem t112163_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,6,8,10,9,2] [] [] t112163 = true := by
  decide +kernel
def t112162 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112162_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,6,8,0,9,2] [] [] t112162 = true := by
  decide +kernel
def t112161 : CertTree := (.conflictDup 1 3 9 11)
theorem t112161_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,6,8,0,9,2] [] [] t112161 = true := by
  decide +kernel
def t112160 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t112160_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,6,8,0,9,2] [10] [] t112160 = true := by
  decide +kernel
def t73692 : CertTree := (.branch false t112220 [(2,t112221),(3,t112222),(5,t112223),(7,t112224)])
theorem t73692_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,0,8,7,2] [] [] t73692 = true := by
  dsimp only [t73692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112220_ok,t112221_ok,t112222_ok,t112223_ok,t112224_ok]
  decide +kernel
def t73691 : CertTree := (.branch false t112215 [(2,t112216),(3,t112217),(5,t112218),(8,t112219)])
theorem t73691_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,8,0,7,2] [] [] t73691 = true := by
  dsimp only [t73691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112215_ok,t112216_ok,t112217_ok,t112218_ok,t112219_ok]
  decide +kernel
def t73690 : CertTree := (.branch false t112210 [(2,t112211),(3,t112212),(7,t112213),(8,t112214)])
theorem t73690_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,6,0,0,7,2] [] [] t73690 = true := by
  dsimp only [t73690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112210_ok,t112211_ok,t112212_ok,t112213_ok,t112214_ok]
  decide +kernel
def t73689 : CertTree := (.branch false t112205 [(2,t112206),(5,t112207),(7,t112208),(8,t112209)])
theorem t73689_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,6,0,0,7,2] [] [] t73689 = true := by
  dsimp only [t73689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112205_ok,t112206_ok,t112207_ok,t112208_ok,t112209_ok]
  decide +kernel
def t73688 : CertTree := (.conflictDup 6 8 8 10)
theorem t73688_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,9,7,8,2] [] [] t73688 = true := by
  decide +kernel
def t73687 : CertTree := (.conflictDup 5 7 8 10)
theorem t73687_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,6,0,7,8,2] [] [] t73687 = true := by
  decide +kernel
def t73686 : CertTree := (.advance 9 11 t112204)
theorem t73686_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,6,0,7,8,2] [] [] t73686 = true := by
  dsimp only [t73686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112204_ok]
  decide +kernel
def t73685 : CertTree := (.conflictDup 1 3 9 11)
theorem t73685_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,6,0,7,8,2] [] [] t73685 = true := by
  decide +kernel
def t73684 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t73684_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,0,7,8,2] [9] [] t73684 = true := by
  decide +kernel
def t73683 : CertTree := (.branch false t112200 [(2,t112201),(3,t112202),(5,t112203)])
theorem t73683_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,8,7,9,2] [] [] t73683 = true := by
  dsimp only [t73683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112200_ok,t112201_ok,t112202_ok,t112203_ok]
  decide +kernel
def t73682 : CertTree := (.conflictDup 5 7 7 9)
theorem t73682_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,6,8,7,0,2] [] [] t73682 = true := by
  decide +kernel
def t73681 : CertTree := (.conflictDup 3 5 6 8)
theorem t73681_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,6,8,7,0,2] [] [] t73681 = true := by
  decide +kernel
def t73680 : CertTree := (.dual 20 [(2,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0x2e5a923c63142908)] [])
theorem t73680_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,6,8,7,0,2] [] [] t73680 = true := by
  decide +kernel
def t73679 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t73679_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,8,7,0,2] [9] [] t73679 = true := by
  decide +kernel
def t73678 : CertTree := (.branch false t112196 [(2,t112197),(3,t112198),(7,t112199)])
theorem t73678_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,6,0,7,9,2] [] [] t73678 = true := by
  dsimp only [t73678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112196_ok,t112197_ok,t112198_ok,t112199_ok]
  decide +kernel
def t73677 : CertTree := (.dual 10003 [(105,p 0x5cb5245a902d4716a30f3c718838c2),(93,p 0x5cb5245a902d4714a30f2c518828c2),(513,p 0x2e5a922d4816a38f2c518828c2),(93,p 0x2e5a922d4816a38f24418820c2),(24,p 0xb96a48f24418820c2),(652,p 0xb96a48b1c318818c2),(105,p 0xb96a4891c318818c2),(35,p 0x5cb5242108)] [])
theorem t73677_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,6,9,7,0,2] [] [] t73677 = true := by
  decide +kernel
def t73676 : CertTree := (.conflictDup 3 5 5 7)
theorem t73676_ok : checkTreeNode 12 85 10 [3,1,0,9,5,8,6,0,7,0,2] [] [] t73676 = true := by
  decide +kernel
def t73675 : CertTree := (.conflictDup 0 3 4 6)
theorem t73675_ok : checkTreeNode 12 85 10 [3,1,9,0,5,8,6,0,7,0,2] [] [] t73675 = true := by
  decide +kernel
def t73674 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73674_ok : checkTreeNode 12 85 10 [3,1,0,0,5,8,6,0,7,0,2] [9] [] t73674 = true := by
  decide +kernel
def t73673 : CertTree := (.branch false t112192 [(2,t112193),(5,t112194),(7,t112195)])
theorem t73673_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,6,0,7,9,2] [] [] t73673 = true := by
  dsimp only [t73673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112192_ok,t112193_ok,t112194_ok,t112195_ok]
  decide +kernel
def t73672 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73672_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,6,9,7,0,2] [] [] t73672 = true := by
  decide +kernel
def t73671 : CertTree := (.branch false t112188 [(2,t112189),(7,t112190),(9,t112191)])
theorem t73671_ok : checkTreeNode 12 85 10 [3,1,0,8,5,9,6,0,7,0,2] [] [] t73671 = true := by
  dsimp only [t73671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112188_ok,t112189_ok,t112190_ok,t112191_ok]
  decide +kernel
def t73670 : CertTree := (.conflictDup 0 3 3 5)
theorem t73670_ok : checkTreeNode 12 85 10 [3,1,9,8,5,0,6,0,7,0,2] [] [] t73670 = true := by
  decide +kernel
def t73669 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73669_ok : checkTreeNode 12 85 10 [3,1,0,8,5,0,6,0,7,0,2] [9] [] t73669 = true := by
  decide +kernel
def t73668 : CertTree := (.branch false t112183 [(3,t112184),(5,t112185),(7,t112186),(9,t112187)])
theorem t73668_ok : checkTreeNode 12 85 10 [3,1,8,0,5,0,6,0,7,0,2] [] [] t73668 = true := by
  dsimp only [t73668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112183_ok,t112184_ok,t112185_ok,t112186_ok,t112187_ok]
  decide +kernel
def t73667 : CertTree := (.advance 9 11 t112182)
theorem t73667_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,7,9,8,2] [] [] t73667 = true := by
  dsimp only [t73667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112182_ok]
  decide +kernel
def t73666 : CertTree := (.advance 9 11 t112181)
theorem t73666_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,6,7,0,8,2] [] [] t73666 = true := by
  dsimp only [t73666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112181_ok]
  decide +kernel
def t73665 : CertTree := (.advance 9 11 t112180)
theorem t73665_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,6,7,0,8,2] [] [] t73665 = true := by
  dsimp only [t73665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112180_ok]
  decide +kernel
def t73664 : CertTree := (.conflictDup 1 3 9 11)
theorem t73664_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,6,7,0,8,2] [] [] t73664 = true := by
  decide +kernel
def t73663 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73663_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,6,7,0,8,2] [9] [] t73663 = true := by
  decide +kernel
def t73662 : CertTree := (.branch false t112175 [(3,t112176),(5,t112177),(8,t112178),(9,t112179)])
theorem t73662_ok : checkTreeNode 12 85 10 [3,1,8,0,5,0,6,7,0,0,2] [] [] t73662 = true := by
  dsimp only [t73662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112175_ok,t112176_ok,t112177_ok,t112178_ok,t112179_ok]
  decide +kernel
def t73661 : CertTree := (.advance 9 11 t112174)
theorem t73661_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,0,9,8,2] [] [] t73661 = true := by
  dsimp only [t73661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112174_ok]
  decide +kernel
def t73660 : CertTree := (.advance 9 11 t112173)
theorem t73660_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,9,0,8,2] [] [] t73660 = true := by
  dsimp only [t73660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112173_ok]
  decide +kernel
def t73659 : CertTree := (.advance 9 11 t112172)
theorem t73659_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,6,0,0,8,2] [] [] t73659 = true := by
  dsimp only [t73659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112172_ok]
  decide +kernel
def t73658 : CertTree := (.conflictDup 1 3 9 11)
theorem t73658_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,6,0,0,8,2] [] [] t73658 = true := by
  decide +kernel
def t73657 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t73657_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,0,0,8,2] [9] [] t73657 = true := by
  decide +kernel
def t73656 : CertTree := (.branch false t112168 [(2,t112169),(3,t112170),(7,t112171)])
theorem t73656_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,0,8,9,2] [] [] t73656 = true := by
  dsimp only [t73656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112168_ok,t112169_ok,t112170_ok,t112171_ok]
  decide +kernel
def t73655 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73655_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,9,8,0,2] [] [] t73655 = true := by
  decide +kernel
def t73654 : CertTree := (.branch false t112164 [(2,t112165),(7,t112166),(9,t112167)])
theorem t73654_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,6,0,8,0,2] [] [] t73654 = true := by
  dsimp only [t73654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112164_ok,t112165_ok,t112166_ok,t112167_ok]
  decide +kernel
def t73653 : CertTree := (.conflictDup 0 3 5 7)
theorem t73653_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,6,0,8,0,2] [] [] t73653 = true := by
  decide +kernel
def t73652 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73652_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,0,8,0,2] [9] [] t73652 = true := by
  decide +kernel
def t73651 : CertTree := (.branch false t112160 [(2,t112161),(3,t112162),(8,t112163)])
theorem t73651_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,8,0,9,2] [] [] t73651 = true := by
  dsimp only [t73651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112160_ok,t112161_ok,t112162_ok,t112163_ok]
  decide +kernel
def t73650 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73650_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,8,9,0,2] [] [] t73650 = true := by
  decide +kernel
def t73649 : CertTree := (.conflictDup 3 5 6 8)
theorem t73649_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,6,8,0,0,2] [] [] t73649 = true := by
  decide +kernel
def t73648 : CertTree := (.conflictDup 0 3 5 7)
theorem t73648_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,6,8,0,0,2] [] [] t73648 = true := by
  decide +kernel
def t73647 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t73647_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,6,8,0,0,2] [9] [] t73647 = true := by
  decide +kernel
def t39734 : CertTree := (.advance 9 11 t73692)
theorem t39734_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,0,8,7,2] [] [] t39734 = true := by
  dsimp only [t39734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73692_ok]
  decide +kernel
def t39733 : CertTree := (.advance 9 11 t73691)
theorem t39733_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,8,0,7,2] [] [] t39733 = true := by
  dsimp only [t39733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73691_ok]
  decide +kernel
def t39732 : CertTree := (.advance 9 11 t73690)
theorem t39732_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,6,0,0,7,2] [] [] t39732 = true := by
  dsimp only [t39732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73690_ok]
  decide +kernel
def t39731 : CertTree := (.advance 9 11 t73689)
theorem t39731_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,6,0,0,7,2] [] [] t39731 = true := by
  dsimp only [t39731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73689_ok]
  decide +kernel
def t39730 : CertTree := (.conflictDup 1 3 9 11)
theorem t39730_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,6,0,0,7,2] [] [] t39730 = true := by
  decide +kernel
def t39729 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t39729_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,0,0,7,2] [8] [] t39729 = true := by
  decide +kernel
def t39728 : CertTree := (.branch false t73684 [(2,t73685),(3,t73686),(5,t73687),(7,t73688)])
theorem t39728_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,0,7,8,2] [] [] t39728 = true := by
  dsimp only [t39728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73684_ok,t73685_ok,t73686_ok,t73687_ok,t73688_ok]
  decide +kernel
def t39727 : CertTree := (.branch false t73679 [(2,t73680),(3,t73681),(5,t73682),(9,t73683)])
theorem t39727_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,8,7,0,2] [] [] t39727 = true := by
  dsimp only [t39727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73679_ok,t73680_ok,t73681_ok,t73682_ok,t73683_ok]
  decide +kernel
def t39726 : CertTree := (.branch false t73674 [(2,t73675),(3,t73676),(7,t73677),(9,t73678)])
theorem t39726_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,6,0,7,0,2] [] [] t39726 = true := by
  dsimp only [t39726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73674_ok,t73675_ok,t73676_ok,t73677_ok,t73678_ok]
  decide +kernel
def t39725 : CertTree := (.branch false t73669 [(2,t73670),(5,t73671),(7,t73672),(9,t73673)])
theorem t39725_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,6,0,7,0,2] [] [] t39725 = true := by
  dsimp only [t39725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73669_ok,t73670_ok,t73671_ok,t73672_ok,t73673_ok]
  decide +kernel
def t39724 : CertTree := (.advance 1 3 t73668)
theorem t39724_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,6,0,7,0,2] [] [] t39724 = true := by
  dsimp only [t39724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73668_ok]
  decide +kernel
def t39723 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39723_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,0,7,0,2] [8] [] t39723 = true := by
  decide +kernel
def t39722 : CertTree := (.branch false t73663 [(2,t73664),(3,t73665),(5,t73666),(8,t73667)])
theorem t39722_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,7,0,8,2] [] [] t39722 = true := by
  dsimp only [t39722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73663_ok,t73664_ok,t73665_ok,t73666_ok,t73667_ok]
  decide +kernel
def t39721 : CertTree := (.dual 10003 [(213,p 0x172d4916a40b51c992628f2c518828c2),(638,p 0x172d4916a40b51c990628d2c518828c2),(213,p 0x172d4916a40b51c990628d2c518820c2),(213,p 0xb96a48b52088e628b1c318818c2)] [])
theorem t39721_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,7,8,0,2] [] [] t39721 = true := by
  decide +kernel
def t39720 : CertTree := (.conflictDup 4 6 6 8)
theorem t39720_ok : checkTreeNode 12 85 9 [3,1,0,0,5,8,6,7,0,0,2] [] [] t39720 = true := by
  decide +kernel
def t39719 : CertTree := (.conflictDup 3 5 6 8)
theorem t39719_ok : checkTreeNode 12 85 9 [3,1,0,8,5,0,6,7,0,0,2] [] [] t39719 = true := by
  decide +kernel
def t39718 : CertTree := (.advance 1 3 t73662)
theorem t39718_ok : checkTreeNode 12 85 9 [3,1,8,0,5,0,6,7,0,0,2] [] [] t39718 = true := by
  dsimp only [t39718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73662_ok]
  decide +kernel
def t39717 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t39717_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,6,7,0,0,2] [8] [] t39717 = true := by
  decide +kernel
def t39716 : CertTree := (.branch false t73657 [(2,t73658),(3,t73659),(7,t73660),(8,t73661)])
theorem t39716_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,6,0,0,8,2] [] [] t39716 = true := by
  dsimp only [t39716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73657_ok,t73658_ok,t73659_ok,t73660_ok,t73661_ok]
  decide +kernel
def t39715 : CertTree := (.branch false t73652 [(2,t73653),(3,t73654),(7,t73655),(9,t73656)])
theorem t39715_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,6,0,8,0,2] [] [] t39715 = true := by
  dsimp only [t39715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73652_ok,t73653_ok,t73654_ok,t73655_ok,t73656_ok]
  decide +kernel
def t39714 : CertTree := (.branch false t73647 [(2,t73648),(3,t73649),(8,t73650),(9,t73651)])
theorem t39714_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,6,8,0,0,2] [] [] t39714 = true := by
  dsimp only [t39714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73647_ok,t73648_ok,t73649_ok,t73650_ok,t73651_ok]
  decide +kernel
def t39713 : CertTree := (.conflictDup 3 5 5 7)
theorem t39713_ok : checkTreeNode 12 85 9 [3,1,0,8,5,7,6,0,0,0,2] [] [] t39713 = true := by
  decide +kernel
def t39712 : CertTree := (.conflictDup 0 3 4 6)
theorem t39712_ok : checkTreeNode 12 85 9 [3,1,8,0,5,7,6,0,0,0,2] [] [] t39712 = true := by
  decide +kernel
def t39711 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t39711_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,6,0,0,0,2] [8] [] t39711 = true := by
  decide +kernel
def t19687 : CertTree := (.conflictDup 1 3 9 11)
theorem t19687_ok : checkTreeNode 12 85 8 [3,1,7,0,5,0,0,0,0,6,2] [] [] t19687 = true := by
  decide +kernel
def t19686 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19686_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,0,0,0,6,2] [7] [] t19686 = true := by
  decide +kernel
def t19671 : CertTree := (.branch false t39729 [(2,t39730),(3,t39731),(5,t39732),(7,t39733),(8,t39734)])
theorem t19671_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,6,0,0,7,2] [] [] t19671 = true := by
  dsimp only [t19671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39729_ok,t39730_ok,t39731_ok,t39732_ok,t39733_ok,t39734_ok]
  decide +kernel
def t19670 : CertTree := (.branch false t39723 [(2,t39724),(3,t39725),(5,t39726),(7,t39727),(9,t39728)])
theorem t19670_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,6,0,7,0,2] [] [] t19670 = true := by
  dsimp only [t19670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39723_ok,t39724_ok,t39725_ok,t39726_ok,t39727_ok,t39728_ok]
  decide +kernel
def t19669 : CertTree := (.branch false t39717 [(2,t39718),(3,t39719),(5,t39720),(8,t39721),(9,t39722)])
theorem t19669_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,6,7,0,0,2] [] [] t19669 = true := by
  dsimp only [t19669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39717_ok,t39718_ok,t39719_ok,t39720_ok,t39721_ok,t39722_ok]
  decide +kernel
def t19668 : CertTree := (.branch false t39711 [(2,t39712),(3,t39713),(7,t39714),(8,t39715),(9,t39716)])
theorem t19668_ok : checkTreeNode 12 85 8 [3,1,0,0,5,7,6,0,0,0,2] [] [] t19668 = true := by
  dsimp only [t19668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39711_ok,t39712_ok,t39713_ok,t39714_ok,t39715_ok,t39716_ok]
  decide +kernel
end Pure12L85
