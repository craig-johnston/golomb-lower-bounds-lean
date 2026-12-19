import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203161 : CertTree := (.conflictDup 1 3 8 11)
theorem t203161_ok : checkTreeNode 12 85 15 [1,3,14,6,9,11,8,13,10,2,5] [] [] t203161 = true := by
  decide +kernel
def t203160 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203160_ok : checkTreeNode 12 85 15 [1,3,0,6,9,11,8,13,10,2,5] [14] [] t203160 = true := by
  decide +kernel
def t190317 : CertTree := (.conflictDup 4 6 7 10)
theorem t190317_ok : checkTreeNode 12 85 14 [1,3,0,6,13,10,8,12,9,2,5] [] [] t190317 = true := by
  decide +kernel
def t190316 : CertTree := (.conflictDup 1 3 8 11)
theorem t190316_ok : checkTreeNode 12 85 14 [1,3,13,6,0,10,8,12,9,2,5] [] [] t190316 = true := by
  decide +kernel
def t190315 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190315_ok : checkTreeNode 12 85 14 [1,3,0,6,0,10,8,12,9,2,5] [13] [] t190315 = true := by
  decide +kernel
def t190314 : CertTree := (.conflictDup 3 6 7 11)
theorem t190314_ok : checkTreeNode 12 85 14 [1,3,0,6,9,13,8,11,10,2,5] [] [] t190314 = true := by
  decide +kernel
def t190313 : CertTree := (.conflictDup 0 3 8 11)
theorem t190313_ok : checkTreeNode 12 85 14 [1,3,13,6,9,0,8,11,10,2,5] [] [] t190313 = true := by
  decide +kernel
def t190312 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190312_ok : checkTreeNode 12 85 14 [1,3,0,6,9,0,8,11,10,2,5] [13] [] t190312 = true := by
  decide +kernel
def t190311 : CertTree := (.branch false t203160 [(2,t203161)])
theorem t190311_ok : checkTreeNode 12 85 14 [1,3,0,6,9,11,8,13,10,2,5] [] [] t190311 = true := by
  dsimp only [t190311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203160_ok,t203161_ok]
  decide +kernel
def t190310 : CertTree := (.conflictDup 0 3 8 11)
theorem t190310_ok : checkTreeNode 12 85 14 [1,3,13,6,9,11,8,0,10,2,5] [] [] t190310 = true := by
  decide +kernel
def t190309 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190309_ok : checkTreeNode 12 85 14 [1,3,0,6,9,11,8,0,10,2,5] [13] [] t190309 = true := by
  decide +kernel
def t190308 : CertTree := (.conflictDup 4 6 7 9)
theorem t190308_ok : checkTreeNode 12 85 14 [1,3,0,6,13,8,10,12,9,2,5] [] [] t190308 = true := by
  decide +kernel
def t190307 : CertTree := (.conflictDup 1 3 8 11)
theorem t190307_ok : checkTreeNode 12 85 14 [1,3,13,6,0,8,10,12,9,2,5] [] [] t190307 = true := by
  decide +kernel
def t190306 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190306_ok : checkTreeNode 12 85 14 [1,3,0,6,0,8,10,12,9,2,5] [13] [] t190306 = true := by
  decide +kernel
def t190305 : CertTree := (.conflictDup 2 4 8 11)
theorem t190305_ok : checkTreeNode 12 85 14 [1,3,13,6,10,8,9,11,12,2,5] [] [] t190305 = true := by
  decide +kernel
def t190304 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t190304_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,9,11,12,2,5] [13] [] t190304 = true := by
  decide +kernel
def t190303 : CertTree := (.conflictDup 5 7 7 10)
theorem t190303_ok : checkTreeNode 12 85 14 [1,3,0,6,8,13,10,12,9,2,5] [] [] t190303 = true := by
  decide +kernel
def t190302 : CertTree := (.conflictDup 1 3 8 11)
theorem t190302_ok : checkTreeNode 12 85 14 [1,3,13,6,8,0,10,12,9,2,5] [] [] t190302 = true := by
  decide +kernel
def t190301 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190301_ok : checkTreeNode 12 85 14 [1,3,0,6,8,0,10,12,9,2,5] [13] [] t190301 = true := by
  decide +kernel
def t190300 : CertTree := (.conflictDup 5 7 7 9)
theorem t190300_ok : checkTreeNode 12 85 14 [1,3,0,6,8,12,10,13,9,2,5] [] [] t190300 = true := by
  decide +kernel
def t190299 : CertTree := (.conflictDup 1 3 8 11)
theorem t190299_ok : checkTreeNode 12 85 14 [1,3,13,6,8,12,10,0,9,2,5] [] [] t190299 = true := by
  decide +kernel
def t190298 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190298_ok : checkTreeNode 12 85 14 [1,3,0,6,8,12,10,0,9,2,5] [13] [] t190298 = true := by
  decide +kernel
def t190297 : CertTree := (.conflictDup 3 6 7 10)
theorem t190297_ok : checkTreeNode 12 85 14 [1,3,0,6,8,10,12,13,9,2,5] [] [] t190297 = true := by
  decide +kernel
def t190296 : CertTree := (.conflictDup 1 3 8 11)
theorem t190296_ok : checkTreeNode 12 85 14 [1,3,13,6,8,10,12,0,9,2,5] [] [] t190296 = true := by
  decide +kernel
def t190295 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190295_ok : checkTreeNode 12 85 14 [1,3,0,6,8,10,12,0,9,2,5] [13] [] t190295 = true := by
  decide +kernel
def t190294 : CertTree := (.conflictDup 4 6 7 10)
theorem t190294_ok : checkTreeNode 12 85 14 [1,3,0,6,8,13,11,9,10,2,5] [] [] t190294 = true := by
  decide +kernel
def t190293 : CertTree := (.conflictDup 0 3 8 11)
theorem t190293_ok : checkTreeNode 12 85 14 [1,3,13,6,8,0,11,9,10,2,5] [] [] t190293 = true := by
  decide +kernel
def t190292 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190292_ok : checkTreeNode 12 85 14 [1,3,0,6,8,0,11,9,10,2,5] [13] [] t190292 = true := by
  decide +kernel
def t190291 : CertTree := (.conflictDup 4 6 7 9)
theorem t190291_ok : checkTreeNode 12 85 14 [1,3,0,6,8,13,9,11,10,2,5] [] [] t190291 = true := by
  decide +kernel
def t190290 : CertTree := (.conflictDup 0 3 8 11)
theorem t190290_ok : checkTreeNode 12 85 14 [1,3,13,6,8,0,9,11,10,2,5] [] [] t190290 = true := by
  decide +kernel
def t190289 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190289_ok : checkTreeNode 12 85 14 [1,3,0,6,8,0,9,11,10,2,5] [13] [] t190289 = true := by
  decide +kernel
def t190288 : CertTree := (.conflictDup 3 6 7 10)
theorem t190288_ok : checkTreeNode 12 85 14 [1,3,0,6,8,11,9,13,10,2,5] [] [] t190288 = true := by
  decide +kernel
def t190287 : CertTree := (.conflictDup 0 3 8 11)
theorem t190287_ok : checkTreeNode 12 85 14 [1,3,13,6,8,11,9,0,10,2,5] [] [] t190287 = true := by
  decide +kernel
def t190286 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190286_ok : checkTreeNode 12 85 14 [1,3,0,6,8,11,9,0,10,2,5] [13] [] t190286 = true := by
  decide +kernel
def t164637 : CertTree := (.branch false t190315 [(2,t190316),(4,t190317)])
theorem t164637_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,8,12,9,2,5] [] [] t164637 = true := by
  dsimp only [t164637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190315_ok,t190316_ok,t190317_ok]
  decide +kernel
def t164636 : CertTree := (.conflictDup 3 5 5 7)
theorem t164636_ok : checkTreeNode 12 85 13 [1,3,0,6,12,10,8,0,9,2,5] [] [] t164636 = true := by
  decide +kernel
def t164635 : CertTree := (.conflictDup 0 3 8 11)
theorem t164635_ok : checkTreeNode 12 85 13 [1,3,12,6,0,10,8,0,9,2,5] [] [] t164635 = true := by
  decide +kernel
def t164634 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164634_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,8,0,9,2,5] [12] [] t164634 = true := by
  decide +kernel
def t164633 : CertTree := (.conflictDup 4 6 7 10)
theorem t164633_ok : checkTreeNode 12 85 13 [1,3,0,6,10,12,8,9,11,2,5] [] [] t164633 = true := by
  decide +kernel
def t164632 : CertTree := (.conflictDup 2 4 8 11)
theorem t164632_ok : checkTreeNode 12 85 13 [1,3,12,6,10,0,8,9,11,2,5] [] [] t164632 = true := by
  decide +kernel
def t164631 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164631_ok : checkTreeNode 12 85 13 [1,3,0,6,10,0,8,9,11,2,5] [12] [] t164631 = true := by
  decide +kernel
def t164630 : CertTree := (.conflictDup 5 7 8 11)
theorem t164630_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,9,12,2,5] [] [] t164630 = true := by
  decide +kernel
def t164629 : CertTree := (.conflictDup 2 5 5 8)
theorem t164629_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,8,9,0,2,5] [] [] t164629 = true := by
  decide +kernel
def t164628 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164628_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,9,0,2,5] [12] [] t164628 = true := by
  decide +kernel
def t164627 : CertTree := (.conflictDup 3 6 7 10)
theorem t164627_ok : checkTreeNode 12 85 13 [1,3,0,6,10,9,8,12,11,2,5] [] [] t164627 = true := by
  decide +kernel
def t164626 : CertTree := (.conflictDup 2 4 8 11)
theorem t164626_ok : checkTreeNode 12 85 13 [1,3,12,6,10,9,8,0,11,2,5] [] [] t164626 = true := by
  decide +kernel
def t164625 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164625_ok : checkTreeNode 12 85 13 [1,3,0,6,10,9,8,0,11,2,5] [12] [] t164625 = true := by
  decide +kernel
def t164624 : CertTree := (.branch false t190312 [(2,t190313),(5,t190314)])
theorem t164624_ok : checkTreeNode 12 85 13 [1,3,0,6,9,0,8,11,10,2,5] [] [] t164624 = true := by
  dsimp only [t164624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190312_ok,t190313_ok,t190314_ok]
  decide +kernel
def t164623 : CertTree := (.branch false t190309 [(2,t190310),(7,t190311)])
theorem t164623_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,8,0,10,2,5] [] [] t164623 = true := by
  dsimp only [t164623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190309_ok,t190310_ok,t190311_ok]
  decide +kernel
def t164622 : CertTree := (.conflictDup 5 7 8 11)
theorem t164622_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,8,10,12,2,5] [] [] t164622 = true := by
  decide +kernel
def t164621 : CertTree := (.conflictDup 2 4 6 8)
theorem t164621_ok : checkTreeNode 12 85 13 [1,3,12,6,9,11,8,10,0,2,5] [] [] t164621 = true := by
  decide +kernel
def t164620 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164620_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,8,10,0,2,5] [12] [] t164620 = true := by
  decide +kernel
def t164619 : CertTree := (.branch false t190306 [(2,t190307),(4,t190308)])
theorem t164619_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,10,12,9,2,5] [] [] t164619 = true := by
  dsimp only [t164619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190306_ok,t190307_ok,t190308_ok]
  decide +kernel
def t164618 : CertTree := (.conflictDup 3 5 5 7)
theorem t164618_ok : checkTreeNode 12 85 13 [1,3,0,6,12,8,10,0,9,2,5] [] [] t164618 = true := by
  decide +kernel
def t164617 : CertTree := (.conflictDup 0 3 8 11)
theorem t164617_ok : checkTreeNode 12 85 13 [1,3,12,6,0,8,10,0,9,2,5] [] [] t164617 = true := by
  decide +kernel
def t164616 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164616_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,10,0,9,2,5] [12] [] t164616 = true := by
  decide +kernel
def t164615 : CertTree := (.conflictDup 6 8 8 11)
theorem t164615_ok : checkTreeNode 12 85 13 [1,3,11,6,0,8,10,9,12,2,5] [] [] t164615 = true := by
  decide +kernel
def t164614 : CertTree := (.conflictDup 3 5 5 7)
theorem t164614_ok : checkTreeNode 12 85 13 [1,3,11,6,12,8,10,9,0,2,5] [] [] t164614 = true := by
  decide +kernel
def t164613 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t164613_ok : checkTreeNode 12 85 13 [1,3,11,6,0,8,10,9,0,2,5] [12] [] t164613 = true := by
  decide +kernel
def t164612 : CertTree := (.conflictDup 5 7 8 11)
theorem t164612_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,11,9,12,2,5] [] [] t164612 = true := by
  decide +kernel
def t164611 : CertTree := (.conflictDup 2 5 5 8)
theorem t164611_ok : checkTreeNode 12 85 13 [1,3,12,6,10,8,11,9,0,2,5] [] [] t164611 = true := by
  decide +kernel
def t164610 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164610_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,11,9,0,2,5] [12] [] t164610 = true := by
  decide +kernel
def t164609 : CertTree := (.conflictDup 3 5 8 11)
theorem t164609_ok : checkTreeNode 12 85 13 [1,3,0,6,12,8,9,10,11,2,5] [] [] t164609 = true := by
  decide +kernel
def t164608 : CertTree := (.conflictDup 2 4 8 11)
theorem t164608_ok : checkTreeNode 12 85 13 [1,3,12,6,0,8,9,10,11,2,5] [] [] t164608 = true := by
  decide +kernel
def t164607 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164607_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,9,10,11,2,5] [12] [] t164607 = true := by
  decide +kernel
def t164606 : CertTree := (.branch false t190304 [(2,t190305)])
theorem t164606_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,9,11,12,2,5] [] [] t164606 = true := by
  dsimp only [t164606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190304_ok,t190305_ok]
  decide +kernel
def t164605 : CertTree := (.conflictDup 2 5 5 8)
theorem t164605_ok : checkTreeNode 12 85 13 [1,3,12,6,10,8,9,11,0,2,5] [] [] t164605 = true := by
  decide +kernel
def t164604 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164604_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,9,11,0,2,5] [12] [] t164604 = true := by
  decide +kernel
def t164603 : CertTree := (.conflictDup 5 7 8 11)
theorem t164603_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,11,10,12,2,5] [] [] t164603 = true := by
  decide +kernel
def t164602 : CertTree := (.conflictDup 1 4 6 8)
theorem t164602_ok : checkTreeNode 12 85 13 [1,3,12,6,9,8,11,10,0,2,5] [] [] t164602 = true := by
  decide +kernel
def t164601 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164601_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,11,10,0,2,5] [12] [] t164601 = true := by
  decide +kernel
def t164600 : CertTree := (.conflictDup 3 6 7 9)
theorem t164600_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,10,11,12,2,5] [] [] t164600 = true := by
  decide +kernel
def t164599 : CertTree := (.conflictDup 1 4 6 8)
theorem t164599_ok : checkTreeNode 12 85 13 [1,3,12,6,9,8,10,11,0,2,5] [] [] t164599 = true := by
  decide +kernel
def t164598 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164598_ok : checkTreeNode 12 85 13 [1,3,0,6,9,8,10,11,0,2,5] [12] [] t164598 = true := by
  decide +kernel
def t164597 : CertTree := (.branch false t190301 [(2,t190302),(5,t190303)])
theorem t164597_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,10,12,9,2,5] [] [] t164597 = true := by
  dsimp only [t164597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190301_ok,t190302_ok,t190303_ok]
  decide +kernel
def t164596 : CertTree := (.branch false t190298 [(2,t190299),(7,t190300)])
theorem t164596_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,10,0,9,2,5] [] [] t164596 = true := by
  dsimp only [t164596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190298_ok,t190299_ok,t190300_ok]
  decide +kernel
def t164595 : CertTree := (.conflictDup 0 3 8 11)
theorem t164595_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,10,0,9,2,5] [] [] t164595 = true := by
  decide +kernel
def t164594 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164594_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,10,0,9,2,5] [12] [] t164594 = true := by
  decide +kernel
def t164593 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t164593_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,0,12,9,2,5] [] [] t164593 = true := by
  decide +kernel
def t164592 : CertTree := (.branch false t190295 [(2,t190296),(7,t190297)])
theorem t164592_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,12,0,9,2,5] [] [] t164592 = true := by
  dsimp only [t164592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190295_ok,t190296_ok,t190297_ok]
  decide +kernel
def t164591 : CertTree := (.conflictDup 0 3 8 11)
theorem t164591_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,0,0,9,2,5] [] [] t164591 = true := by
  decide +kernel
def t164590 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t164590_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,0,0,9,2,5] [12] [] t164590 = true := by
  decide +kernel
def t164589 : CertTree := (.branch false t190292 [(2,t190293),(5,t190294)])
theorem t164589_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,11,9,10,2,5] [] [] t164589 = true := by
  dsimp only [t164589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190292_ok,t190293_ok,t190294_ok]
  decide +kernel
def t164588 : CertTree := (.conflictDup 5 7 7 10)
theorem t164588_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,10,9,11,2,5] [] [] t164588 = true := by
  decide +kernel
def t164587 : CertTree := (.conflictDup 2 4 8 11)
theorem t164587_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,10,9,11,2,5] [] [] t164587 = true := by
  decide +kernel
def t164586 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164586_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,10,9,11,2,5] [12] [] t164586 = true := by
  decide +kernel
def t164585 : CertTree := (.conflictDup 3 5 8 10)
theorem t164585_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,11,9,12,2,5] [] [] t164585 = true := by
  decide +kernel
def t164584 : CertTree := (.conflictDup 0 5 5 8)
theorem t164584_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,11,9,0,2,5] [] [] t164584 = true := by
  decide +kernel
def t164583 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164583_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,11,9,0,2,5] [12] [] t164583 = true := by
  decide +kernel
def t164582 : CertTree := (.branch false t190289 [(2,t190290),(5,t190291)])
theorem t164582_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,9,11,10,2,5] [] [] t164582 = true := by
  dsimp only [t164582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190289_ok,t190290_ok,t190291_ok]
  decide +kernel
def t164581 : CertTree := (.branch false t190286 [(2,t190287),(7,t190288)])
theorem t164581_ok : checkTreeNode 12 85 13 [1,3,0,6,8,11,9,0,10,2,5] [] [] t164581 = true := by
  dsimp only [t164581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190286_ok,t190287_ok,t190288_ok]
  decide +kernel
def t164580 : CertTree := (.conflictDup 5 7 7 9)
theorem t164580_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,9,10,11,2,5] [] [] t164580 = true := by
  decide +kernel
def t164579 : CertTree := (.conflictDup 2 4 8 11)
theorem t164579_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,9,10,11,2,5] [] [] t164579 = true := by
  decide +kernel
def t164578 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164578_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,9,10,11,2,5] [12] [] t164578 = true := by
  decide +kernel
def t164577 : CertTree := (.conflictDup 5 7 8 11)
theorem t164577_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,9,11,12,2,5] [] [] t164577 = true := by
  decide +kernel
def t164576 : CertTree := (.conflictDup 0 5 5 8)
theorem t164576_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,9,11,0,2,5] [] [] t164576 = true := by
  decide +kernel
def t164575 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164575_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,9,11,0,2,5] [12] [] t164575 = true := by
  decide +kernel
def t164574 : CertTree := (.conflictDup 3 5 8 10)
theorem t164574_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,11,10,12,2,5] [] [] t164574 = true := by
  decide +kernel
def t164573 : CertTree := (.conflictDup 1 4 6 8)
theorem t164573_ok : checkTreeNode 12 85 13 [1,3,12,6,8,9,11,10,0,2,5] [] [] t164573 = true := by
  decide +kernel
def t164572 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164572_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,11,10,0,2,5] [12] [] t164572 = true := by
  decide +kernel
def t164571 : CertTree := (.conflictDup 3 6 7 9)
theorem t164571_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,12,11,2,5] [] [] t164571 = true := by
  decide +kernel
def t164570 : CertTree := (.conflictDup 2 4 8 11)
theorem t164570_ok : checkTreeNode 12 85 13 [1,3,12,6,8,9,10,0,11,2,5] [] [] t164570 = true := by
  decide +kernel
def t164569 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164569_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,0,11,2,5] [12] [] t164569 = true := by
  decide +kernel
def t164568 : CertTree := (.conflictDup 5 7 8 11)
theorem t164568_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,11,12,2,5] [] [] t164568 = true := by
  decide +kernel
def t164567 : CertTree := (.conflictDup 1 4 6 8)
theorem t164567_ok : checkTreeNode 12 85 13 [1,3,12,6,8,9,10,11,0,2,5] [] [] t164567 = true := by
  decide +kernel
def t164566 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164566_ok : checkTreeNode 12 85 13 [1,3,0,6,8,9,10,11,0,2,5] [12] [] t164566 = true := by
  decide +kernel
def t127670 : CertTree := (.branch false t164634 [(2,t164635),(4,t164636),(7,t164637)])
theorem t127670_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,0,9,2,5] [] [] t127670 = true := by
  dsimp only [t127670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164634_ok,t164635_ok,t164636_ok,t164637_ok]
  decide +kernel
def t127669 : CertTree := (.conflictDup 5 7 8 11)
theorem t127669_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,9,11,2,5] [] [] t127669 = true := by
  decide +kernel
def t127668 : CertTree := (.conflictDup 3 5 6 8)
theorem t127668_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,8,9,0,2,5] [] [] t127668 = true := by
  decide +kernel
def t127667 : CertTree := (.conflictDup 2 4 6 8)
theorem t127667_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,8,9,0,2,5] [] [] t127667 = true := by
  decide +kernel
def t127666 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127666_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,9,0,2,5] [11] [] t127666 = true := by
  decide +kernel
def t127665 : CertTree := (.branch false t164631 [(2,t164632),(5,t164633)])
theorem t127665_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,9,11,2,5] [] [] t127665 = true := by
  dsimp only [t127665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164631_ok,t164632_ok,t164633_ok]
  decide +kernel
def t127664 : CertTree := (.branch false t164628 [(2,t164629),(8,t164630)])
theorem t127664_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,8,9,0,2,5] [] [] t127664 = true := by
  dsimp only [t127664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164628_ok,t164629_ok,t164630_ok]
  decide +kernel
def t127663 : CertTree := (.conflictDup 2 4 6 8)
theorem t127663_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,8,9,0,2,5] [] [] t127663 = true := by
  decide +kernel
def t127662 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127662_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,9,0,2,5] [11] [] t127662 = true := by
  decide +kernel
def t127661 : CertTree := (.conflictDup 6 8 8 11)
theorem t127661_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,8,10,11,2,5] [] [] t127661 = true := by
  decide +kernel
def t127660 : CertTree := (.conflictDup 3 5 5 7)
theorem t127660_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,8,10,0,2,5] [] [] t127660 = true := by
  decide +kernel
def t127659 : CertTree := (.conflictDup 2 4 5 7)
theorem t127659_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,8,10,0,2,5] [] [] t127659 = true := by
  decide +kernel
def t127658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127658_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,8,10,0,2,5] [11] [] t127658 = true := by
  decide +kernel
def t127657 : CertTree := (.branch false t164625 [(2,t164626),(7,t164627)])
theorem t127657_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,8,0,11,2,5] [] [] t127657 = true := by
  dsimp only [t127657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164625_ok,t164626_ok,t164627_ok]
  decide +kernel
def t127656 : CertTree := (.conflictDup 4 6 6 8)
theorem t127656_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,8,11,0,2,5] [] [] t127656 = true := by
  decide +kernel
def t127655 : CertTree := (.conflictDup 2 4 5 7)
theorem t127655_ok : checkTreeNode 12 85 12 [1,3,11,6,10,9,8,0,0,2,5] [] [] t127655 = true := by
  decide +kernel
def t127654 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127654_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,8,0,0,2,5] [11] [] t127654 = true := by
  decide +kernel
def t127653 : CertTree := (.advance 8 10 t164624)
theorem t127653_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,8,11,10,2,5] [] [] t127653 = true := by
  dsimp only [t127653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164624_ok]
  decide +kernel
def t127652 : CertTree := (.advance 8 10 t164623)
theorem t127652_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,8,0,10,2,5] [] [] t127652 = true := by
  dsimp only [t127652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164623_ok]
  decide +kernel
def t127651 : CertTree := (.conflictDup 2 4 8 11)
theorem t127651_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,8,0,10,2,5] [] [] t127651 = true := by
  decide +kernel
def t127650 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t127650_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,8,0,10,2,5] [11] [] t127650 = true := by
  decide +kernel
def t127649 : CertTree := (.conflictDup 6 8 8 11)
theorem t127649_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,8,10,11,2,5] [] [] t127649 = true := by
  decide +kernel
def t127648 : CertTree := (.branch false t164620 [(2,t164621),(8,t164622)])
theorem t127648_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,8,10,0,2,5] [] [] t127648 = true := by
  dsimp only [t127648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164620_ok,t164621_ok,t164622_ok]
  decide +kernel
def t127647 : CertTree := (.conflictDup 0 3 3 5)
theorem t127647_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,8,10,0,2,5] [] [] t127647 = true := by
  decide +kernel
def t127646 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127646_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,8,10,0,2,5] [11] [] t127646 = true := by
  decide +kernel
def t127645 : CertTree := (.conflictDup 5 7 8 11)
theorem t127645_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,8,0,11,2,5] [] [] t127645 = true := by
  decide +kernel
def t127644 : CertTree := (.conflictDup 4 6 6 8)
theorem t127644_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,8,11,0,2,5] [] [] t127644 = true := by
  decide +kernel
def t127643 : CertTree := (.conflictDup 0 3 3 5)
theorem t127643_ok : checkTreeNode 12 85 12 [1,3,11,6,9,10,8,0,0,2,5] [] [] t127643 = true := by
  decide +kernel
def t127642 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127642_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,8,0,0,2,5] [11] [] t127642 = true := by
  decide +kernel
def t127641 : CertTree := (.branch false t164616 [(2,t164617),(4,t164618),(7,t164619)])
theorem t127641_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,0,9,2,5] [] [] t127641 = true := by
  dsimp only [t127641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164616_ok,t164617_ok,t164618_ok,t164619_ok]
  decide +kernel
def t127640 : CertTree := (.conflictDup 5 7 7 9)
theorem t127640_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,11,9,10,2,5] [] [] t127640 = true := by
  decide +kernel
def t127639 : CertTree := (.conflictDup 3 5 8 11)
theorem t127639_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,0,9,10,2,5] [] [] t127639 = true := by
  decide +kernel
def t127638 : CertTree := (.conflictDup 2 4 8 11)
theorem t127638_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,0,9,10,2,5] [] [] t127638 = true := by
  decide +kernel
def t127637 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127637_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,0,9,10,2,5] [11] [] t127637 = true := by
  decide +kernel
def t127636 : CertTree := (.conflictDup 5 7 8 11)
theorem t127636_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,9,11,2,5] [] [] t127636 = true := by
  decide +kernel
def t127635 : CertTree := (.conflictDup 4 6 6 8)
theorem t127635_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,10,9,0,2,5] [] [] t127635 = true := by
  decide +kernel
def t127634 : CertTree := (.branch false t164613 [(4,t164614),(8,t164615)])
theorem t127634_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,10,9,0,2,5] [] [] t127634 = true := by
  dsimp only [t127634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164613_ok,t164614_ok,t164615_ok]
  decide +kernel
def t127633 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127633_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,9,0,2,5] [11] [] t127633 = true := by
  decide +kernel
def t127632 : CertTree := (.conflictDup 4 6 8 11)
theorem t127632_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,9,11,2,5] [] [] t127632 = true := by
  decide +kernel
def t127631 : CertTree := (.branch false t164610 [(2,t164611),(8,t164612)])
theorem t127631_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,11,9,0,2,5] [] [] t127631 = true := by
  dsimp only [t127631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164610_ok,t164611_ok,t164612_ok]
  decide +kernel
def t127630 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t127630_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,0,9,0,2,5] [] [] t127630 = true := by
  decide +kernel
def t127629 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127629_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,9,0,2,5] [11] [] t127629 = true := by
  decide +kernel
def t127628 : CertTree := (.branch false t164607 [(2,t164608),(4,t164609)])
theorem t127628_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,9,10,11,2,5] [] [] t127628 = true := by
  dsimp only [t127628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164607_ok,t164608_ok,t164609_ok]
  decide +kernel
def t127627 : CertTree := (.conflictDup 4 6 6 8)
theorem t127627_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,9,10,0,2,5] [] [] t127627 = true := by
  decide +kernel
def t127626 : CertTree := (.conflictDup 2 4 5 7)
theorem t127626_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,9,10,0,2,5] [] [] t127626 = true := by
  decide +kernel
def t127625 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127625_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,9,10,0,2,5] [11] [] t127625 = true := by
  decide +kernel
def t127624 : CertTree := (.conflictDup 4 6 8 11)
theorem t127624_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,9,0,11,2,5] [] [] t127624 = true := by
  decide +kernel
def t127623 : CertTree := (.branch false t164604 [(2,t164605),(8,t164606)])
theorem t127623_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,9,11,0,2,5] [] [] t127623 = true := by
  dsimp only [t127623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164604_ok,t164605_ok,t164606_ok]
  decide +kernel
def t127622 : CertTree := (.conflictDup 2 4 5 7)
theorem t127622_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,9,0,0,2,5] [] [] t127622 = true := by
  decide +kernel
def t127621 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127621_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,9,0,0,2,5] [11] [] t127621 = true := by
  decide +kernel
def t127620 : CertTree := (.conflictDup 3 6 7 10)
theorem t127620_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,0,10,11,2,5] [] [] t127620 = true := by
  decide +kernel
def t127619 : CertTree := (.branch false t164601 [(2,t164602),(8,t164603)])
theorem t127619_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,11,10,0,2,5] [] [] t127619 = true := by
  dsimp only [t127619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164601_ok,t164602_ok,t164603_ok]
  decide +kernel
def t127618 : CertTree := (.conflictDup 2 4 4 6)
theorem t127618_ok : checkTreeNode 12 85 12 [1,3,11,6,9,8,0,10,0,2,5] [] [] t127618 = true := by
  decide +kernel
def t127617 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127617_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,0,10,0,2,5] [11] [] t127617 = true := by
  decide +kernel
def t127616 : CertTree := (.conflictDup 5 7 8 11)
theorem t127616_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,10,0,11,2,5] [] [] t127616 = true := by
  decide +kernel
def t127615 : CertTree := (.branch false t164598 [(2,t164599),(8,t164600)])
theorem t127615_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,10,11,0,2,5] [] [] t127615 = true := by
  dsimp only [t127615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164598_ok,t164599_ok,t164600_ok]
  decide +kernel
def t127614 : CertTree := (.conflictDup 2 4 4 6)
theorem t127614_ok : checkTreeNode 12 85 12 [1,3,11,6,9,8,10,0,0,2,5] [] [] t127614 = true := by
  decide +kernel
def t127613 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127613_ok : checkTreeNode 12 85 12 [1,3,0,6,9,8,10,0,0,2,5] [11] [] t127613 = true := by
  decide +kernel
def t127612 : CertTree := (.branch false t164594 [(2,t164595),(5,t164596),(7,t164597)])
theorem t127612_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,0,9,2,5] [] [] t127612 = true := by
  dsimp only [t127612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164594_ok,t164595_ok,t164596_ok,t164597_ok]
  decide +kernel
def t127611 : CertTree := (.branch false t164590 [(2,t164591),(6,t164592),(7,t164593)])
theorem t127611_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,0,0,9,2,5] [] [] t127611 = true := by
  dsimp only [t127611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164590_ok,t164591_ok,t164592_ok,t164593_ok]
  decide +kernel
def t127610 : CertTree := (.advance 8 10 t164589)
theorem t127610_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,11,9,10,2,5] [] [] t127610 = true := by
  dsimp only [t127610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164589_ok]
  decide +kernel
def t127609 : CertTree := (.conflictDup 4 6 7 9)
theorem t127609_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,0,9,10,2,5] [] [] t127609 = true := by
  decide +kernel
def t127608 : CertTree := (.conflictDup 2 4 8 11)
theorem t127608_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,0,9,10,2,5] [] [] t127608 = true := by
  decide +kernel
def t127607 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127607_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,0,9,10,2,5] [11] [] t127607 = true := by
  decide +kernel
def t127606 : CertTree := (.branch false t164586 [(2,t164587),(5,t164588)])
theorem t127606_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,9,11,2,5] [] [] t127606 = true := by
  dsimp only [t127606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164586_ok,t164587_ok,t164588_ok]
  decide +kernel
def t127605 : CertTree := (.conflictDup 4 6 6 8)
theorem t127605_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,10,9,0,2,5] [] [] t127605 = true := by
  decide +kernel
def t127604 : CertTree := (.conflictDup 1 3 3 5)
theorem t127604_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,10,9,0,2,5] [] [] t127604 = true := by
  decide +kernel
def t127603 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127603_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,9,0,2,5] [11] [] t127603 = true := by
  decide +kernel
def t127602 : CertTree := (.conflictDup 4 6 8 11)
theorem t127602_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,0,9,11,2,5] [] [] t127602 = true := by
  decide +kernel
def t127601 : CertTree := (.branch false t164583 [(2,t164584),(8,t164585)])
theorem t127601_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,11,9,0,2,5] [] [] t127601 = true := by
  dsimp only [t127601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164583_ok,t164584_ok,t164585_ok]
  decide +kernel
def t127600 : CertTree := (.conflictDup 1 3 3 5)
theorem t127600_ok : checkTreeNode 12 85 12 [1,3,11,6,8,10,0,9,0,2,5] [] [] t127600 = true := by
  decide +kernel
def t127599 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127599_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,0,9,0,2,5] [11] [] t127599 = true := by
  decide +kernel
def t127598 : CertTree := (.advance 8 10 t164582)
theorem t127598_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,11,10,2,5] [] [] t127598 = true := by
  dsimp only [t127598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164582_ok]
  decide +kernel
def t127597 : CertTree := (.advance 8 10 t164581)
theorem t127597_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,9,0,10,2,5] [] [] t127597 = true := by
  dsimp only [t127597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164581_ok]
  decide +kernel
def t127596 : CertTree := (.conflictDup 2 4 8 11)
theorem t127596_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,9,0,10,2,5] [] [] t127596 = true := by
  decide +kernel
def t127595 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t127595_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,0,10,2,5] [11] [] t127595 = true := by
  decide +kernel
def t127594 : CertTree := (.branch false t164578 [(2,t164579),(5,t164580)])
theorem t127594_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,10,11,2,5] [] [] t127594 = true := by
  dsimp only [t127594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164578_ok,t164579_ok,t164580_ok]
  decide +kernel
def t127593 : CertTree := (.conflictDup 4 6 6 8)
theorem t127593_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,9,10,0,2,5] [] [] t127593 = true := by
  decide +kernel
def t127592 : CertTree := (.conflictDup 1 3 3 5)
theorem t127592_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,9,10,0,2,5] [] [] t127592 = true := by
  decide +kernel
def t127591 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127591_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,9,10,0,2,5] [11] [] t127591 = true := by
  decide +kernel
def t127590 : CertTree := (.conflictDup 4 6 8 11)
theorem t127590_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,9,0,11,2,5] [] [] t127590 = true := by
  decide +kernel
def t127589 : CertTree := (.branch false t164575 [(2,t164576),(8,t164577)])
theorem t127589_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,9,11,0,2,5] [] [] t127589 = true := by
  dsimp only [t127589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164575_ok,t164576_ok,t164577_ok]
  decide +kernel
def t127588 : CertTree := (.conflictDup 1 3 3 5)
theorem t127588_ok : checkTreeNode 12 85 12 [1,3,11,6,8,10,9,0,0,2,5] [] [] t127588 = true := by
  decide +kernel
def t127587 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127587_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,9,0,0,2,5] [11] [] t127587 = true := by
  decide +kernel
def t127586 : CertTree := (.conflictDup 3 6 7 10)
theorem t127586_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,0,10,11,2,5] [] [] t127586 = true := by
  decide +kernel
def t127585 : CertTree := (.branch false t164572 [(2,t164573),(8,t164574)])
theorem t127585_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,11,10,0,2,5] [] [] t127585 = true := by
  dsimp only [t127585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164572_ok,t164573_ok,t164574_ok]
  decide +kernel
def t127584 : CertTree := (.conflictDup 2 4 4 6)
theorem t127584_ok : checkTreeNode 12 85 12 [1,3,11,6,8,9,0,10,0,2,5] [] [] t127584 = true := by
  decide +kernel
def t127583 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127583_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,0,10,0,2,5] [11] [] t127583 = true := by
  decide +kernel
def t127582 : CertTree := (.branch false t164569 [(2,t164570),(7,t164571)])
theorem t127582_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,10,0,11,2,5] [] [] t127582 = true := by
  dsimp only [t127582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164569_ok,t164570_ok,t164571_ok]
  decide +kernel
def t127581 : CertTree := (.branch false t164566 [(2,t164567),(8,t164568)])
theorem t127581_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,10,11,0,2,5] [] [] t127581 = true := by
  dsimp only [t127581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164566_ok,t164567_ok,t164568_ok]
  decide +kernel
def t127580 : CertTree := (.conflictDup 2 4 4 6)
theorem t127580_ok : checkTreeNode 12 85 12 [1,3,11,6,8,9,10,0,0,2,5] [] [] t127580 = true := by
  decide +kernel
def t127579 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127579_ok : checkTreeNode 12 85 12 [1,3,0,6,8,9,10,0,0,2,5] [11] [] t127579 = true := by
  decide +kernel
def t90545 : CertTree := (.dual 10002 [(1667,p 0x79a294824418820c2),(5000,p 0x1a294a)] [])
theorem t90545_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,10,9,2,5] [] [] t90545 = true := by
  decide +kernel
def t90544 : CertTree := (.advance 8 10 t127670)
theorem t90544_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,8,0,9,2,5] [] [] t90544 = true := by
  dsimp only [t90544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127670_ok]
  decide +kernel
def t90543 : CertTree := (.conflictDup 3 5 8 11)
theorem t90543_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,8,0,9,2,5] [] [] t90543 = true := by
  decide +kernel
def t90542 : CertTree := (.conflictDup 2 4 8 11)
theorem t90542_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,8,0,9,2,5] [] [] t90542 = true := by
  decide +kernel
def t90541 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t90541_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,0,9,2,5] [10] [] t90541 = true := by
  decide +kernel
def t90540 : CertTree := (.conflictDup 6 8 8 11)
theorem t90540_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,9,10,2,5] [] [] t90540 = true := by
  decide +kernel
def t90539 : CertTree := (.branch false t127666 [(2,t127667),(4,t127668),(8,t127669)])
theorem t90539_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,8,9,0,2,5] [] [] t90539 = true := by
  dsimp only [t90539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127666_ok,t127667_ok,t127668_ok,t127669_ok]
  decide +kernel
def t90538 : CertTree := (.branch false t127662 [(2,t127663),(5,t127664),(8,t127665)])
theorem t90538_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,8,9,0,2,5] [] [] t90538 = true := by
  dsimp only [t90538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127662_ok,t127663_ok,t127664_ok,t127665_ok]
  decide +kernel
def t90537 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t90537_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,8,9,0,2,5] [] [] t90537 = true := by
  decide +kernel
def t90536 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90536_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,9,0,2,5] [10] [] t90536 = true := by
  decide +kernel
def t90535 : CertTree := (.conflictDup 5 7 8 11)
theorem t90535_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,8,0,10,2,5] [] [] t90535 = true := by
  decide +kernel
def t90534 : CertTree := (.branch false t127658 [(2,t127659),(4,t127660),(8,t127661)])
theorem t90534_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,8,10,0,2,5] [] [] t90534 = true := by
  dsimp only [t90534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127658_ok,t127659_ok,t127660_ok,t127661_ok]
  decide +kernel
def t90533 : CertTree := (.branch false t127654 [(2,t127655),(7,t127656),(8,t127657)])
theorem t90533_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,8,0,0,2,5] [] [] t90533 = true := by
  dsimp only [t90533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127654_ok,t127655_ok,t127656_ok,t127657_ok]
  decide +kernel
def t90532 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t90532_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,8,0,0,2,5] [] [] t90532 = true := by
  decide +kernel
def t90531 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90531_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,8,0,0,2,5] [10] [] t90531 = true := by
  decide +kernel
def t90530 : CertTree := (.branch false t127650 [(2,t127651),(5,t127652),(7,t127653)])
theorem t90530_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,8,0,10,2,5] [] [] t90530 = true := by
  dsimp only [t90530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127650_ok,t127651_ok,t127652_ok,t127653_ok]
  decide +kernel
def t90529 : CertTree := (.branch false t127646 [(2,t127647),(5,t127648),(8,t127649)])
theorem t90529_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,8,10,0,2,5] [] [] t90529 = true := by
  dsimp only [t90529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127646_ok,t127647_ok,t127648_ok,t127649_ok]
  decide +kernel
def t90528 : CertTree := (.branch false t127642 [(2,t127643),(7,t127644),(8,t127645)])
theorem t90528_ok : checkTreeNode 12 85 11 [1,3,0,6,9,10,8,0,0,2,5] [] [] t90528 = true := by
  dsimp only [t90528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127642_ok,t127643_ok,t127644_ok,t127645_ok]
  decide +kernel
def t90527 : CertTree := (.dual 6 [(1,p 0xbaa4a0e4473143188)] [])
theorem t90527_ok : checkTreeNode 12 85 11 [1,3,10,6,9,0,8,0,0,2,5] [] [] t90527 = true := by
  decide +kernel
def t90526 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90526_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,8,0,0,2,5] [10] [] t90526 = true := by
  decide +kernel
def t90525 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t90525_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,10,9,2,5] [] [] t90525 = true := by
  decide +kernel
def t90524 : CertTree := (.advance 8 10 t127641)
theorem t90524_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,0,9,2,5] [] [] t90524 = true := by
  dsimp only [t90524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127641_ok]
  decide +kernel
def t90523 : CertTree := (.conflictDup 3 5 8 11)
theorem t90523_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,0,9,2,5] [] [] t90523 = true := by
  decide +kernel
def t90522 : CertTree := (.conflictDup 2 4 8 11)
theorem t90522_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,0,9,2,5] [] [] t90522 = true := by
  decide +kernel
def t90521 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t90521_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,0,9,2,5] [10] [] t90521 = true := by
  decide +kernel
def t90520 : CertTree := (.branch false t127637 [(2,t127638),(4,t127639),(6,t127640)])
theorem t90520_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,9,10,2,5] [] [] t90520 = true := by
  dsimp only [t90520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127637_ok,t127638_ok,t127639_ok,t127640_ok]
  decide +kernel
def t90519 : CertTree := (.branch false t127633 [(2,t127634),(4,t127635),(8,t127636)])
theorem t90519_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,9,0,2,5] [] [] t90519 = true := by
  dsimp only [t90519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127633_ok,t127634_ok,t127635_ok,t127636_ok]
  decide +kernel
def t90518 : CertTree := (.branch false t127629 [(2,t127630),(6,t127631),(8,t127632)])
theorem t90518_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,9,0,2,5] [] [] t90518 = true := by
  dsimp only [t90518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127629_ok,t127630_ok,t127631_ok,t127632_ok]
  decide +kernel
def t90517 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t90517_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,9,0,2,5] [] [] t90517 = true := by
  decide +kernel
def t90516 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90516_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,9,0,2,5] [10] [] t90516 = true := by
  decide +kernel
def t90515 : CertTree := (.conflictDup 5 7 8 11)
theorem t90515_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,0,10,2,5] [] [] t90515 = true := by
  decide +kernel
def t90514 : CertTree := (.branch false t127625 [(2,t127626),(4,t127627),(8,t127628)])
theorem t90514_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,10,0,2,5] [] [] t90514 = true := by
  dsimp only [t90514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127625_ok,t127626_ok,t127627_ok,t127628_ok]
  decide +kernel
def t90513 : CertTree := (.branch false t127621 [(2,t127622),(7,t127623),(8,t127624)])
theorem t90513_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,9,0,0,2,5] [] [] t90513 = true := by
  dsimp only [t90513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127621_ok,t127622_ok,t127623_ok,t127624_ok]
  decide +kernel
def t90512 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t90512_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,9,0,0,2,5] [] [] t90512 = true := by
  decide +kernel
def t90511 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90511_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,9,0,0,2,5] [10] [] t90511 = true := by
  decide +kernel
def t90510 : CertTree := (.conflictDup 4 6 8 11)
theorem t90510_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,0,10,2,5] [] [] t90510 = true := by
  decide +kernel
def t90509 : CertTree := (.branch false t127617 [(2,t127618),(6,t127619),(8,t127620)])
theorem t90509_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,10,0,2,5] [] [] t90509 = true := by
  dsimp only [t90509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127617_ok,t127618_ok,t127619_ok,t127620_ok]
  decide +kernel
def t90508 : CertTree := (.branch false t127613 [(2,t127614),(7,t127615),(8,t127616)])
theorem t90508_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,10,0,0,2,5] [] [] t90508 = true := by
  dsimp only [t90508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127613_ok,t127614_ok,t127615_ok,t127616_ok]
  decide +kernel
def t90507 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t90507_ok : checkTreeNode 12 85 11 [1,3,10,6,9,8,0,0,0,2,5] [] [] t90507 = true := by
  decide +kernel
def t90506 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90506_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,0,0,2,5] [10] [] t90506 = true := by
  decide +kernel
def t90505 : CertTree := (.dual 10003 [(1429,p 0x113c631431882c418820c2),(4285,p 0x1e318c),(1429,p 0x39ce)] [])
theorem t90505_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,10,9,2,5] [] [] t90505 = true := by
  decide +kernel
def t90504 : CertTree := (.advance 8 10 t127612)
theorem t90504_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,10,0,9,2,5] [] [] t90504 = true := by
  dsimp only [t90504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127612_ok]
  decide +kernel
def t90503 : CertTree := (.advance 8 10 t127611)
theorem t90503_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,0,0,9,2,5] [] [] t90503 = true := by
  dsimp only [t90503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127611_ok]
  decide +kernel
def t90502 : CertTree := (.conflictDup 2 4 8 11)
theorem t90502_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,0,0,9,2,5] [] [] t90502 = true := by
  decide +kernel
def t90501 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t90501_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,0,9,2,5] [10] [] t90501 = true := by
  decide +kernel
def t90500 : CertTree := (.branch false t127607 [(2,t127608),(5,t127609),(6,t127610)])
theorem t90500_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,9,10,2,5] [] [] t90500 = true := by
  dsimp only [t90500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127607_ok,t127608_ok,t127609_ok,t127610_ok]
  decide +kernel
def t90499 : CertTree := (.branch false t127603 [(2,t127604),(5,t127605),(8,t127606)])
theorem t90499_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,10,9,0,2,5] [] [] t90499 = true := by
  dsimp only [t90499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127603_ok,t127604_ok,t127605_ok,t127606_ok]
  decide +kernel
def t90498 : CertTree := (.branch false t127599 [(2,t127600),(6,t127601),(8,t127602)])
theorem t90498_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,0,9,0,2,5] [] [] t90498 = true := by
  dsimp only [t90498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127599_ok,t127600_ok,t127601_ok,t127602_ok]
  decide +kernel
def t90497 : CertTree := (.conflictDup 0 3 3 5)
theorem t90497_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,0,9,0,2,5] [] [] t90497 = true := by
  decide +kernel
def t90496 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90496_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,9,0,2,5] [10] [] t90496 = true := by
  decide +kernel
def t90495 : CertTree := (.branch false t127595 [(2,t127596),(5,t127597),(7,t127598)])
theorem t90495_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,0,10,2,5] [] [] t90495 = true := by
  dsimp only [t90495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127595_ok,t127596_ok,t127597_ok,t127598_ok]
  decide +kernel
def t90494 : CertTree := (.branch false t127591 [(2,t127592),(5,t127593),(8,t127594)])
theorem t90494_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,10,0,2,5] [] [] t90494 = true := by
  dsimp only [t90494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127591_ok,t127592_ok,t127593_ok,t127594_ok]
  decide +kernel
def t90493 : CertTree := (.branch false t127587 [(2,t127588),(7,t127589),(8,t127590)])
theorem t90493_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,9,0,0,2,5] [] [] t90493 = true := by
  dsimp only [t90493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127587_ok,t127588_ok,t127589_ok,t127590_ok]
  decide +kernel
def t90492 : CertTree := (.conflictDup 0 3 3 5)
theorem t90492_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,9,0,0,2,5] [] [] t90492 = true := by
  decide +kernel
def t90491 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90491_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,9,0,0,2,5] [10] [] t90491 = true := by
  decide +kernel
def t90490 : CertTree := (.conflictDup 4 6 8 11)
theorem t90490_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,0,10,2,5] [] [] t90490 = true := by
  decide +kernel
def t90489 : CertTree := (.branch false t127583 [(2,t127584),(6,t127585),(8,t127586)])
theorem t90489_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,10,0,2,5] [] [] t90489 = true := by
  dsimp only [t90489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127583_ok,t127584_ok,t127585_ok,t127586_ok]
  decide +kernel
def t90488 : CertTree := (.branch false t127579 [(2,t127580),(7,t127581),(8,t127582)])
theorem t90488_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,10,0,0,2,5] [] [] t90488 = true := by
  dsimp only [t90488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127579_ok,t127580_ok,t127581_ok,t127582_ok]
  decide +kernel
def t90487 : CertTree := (.conflictDup 0 3 3 5)
theorem t90487_ok : checkTreeNode 12 85 11 [1,3,10,6,8,9,0,0,0,2,5] [] [] t90487 = true := by
  decide +kernel
def t90486 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90486_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,0,0,2,5] [10] [] t90486 = true := by
  decide +kernel
def t54449 : CertTree := (.branch false t90541 [(2,t90542),(4,t90543),(5,t90544),(7,t90545)])
theorem t54449_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,0,9,2,5] [] [] t54449 = true := by
  dsimp only [t54449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90541_ok,t90542_ok,t90543_ok,t90544_ok,t90545_ok]
  decide +kernel
def t54448 : CertTree := (.branch false t90536 [(2,t90537),(4,t90538),(5,t90539),(8,t90540)])
theorem t54448_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,9,0,2,5] [] [] t54448 = true := by
  dsimp only [t54448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90536_ok,t90537_ok,t90538_ok,t90539_ok,t90540_ok]
  decide +kernel
def t54447 : CertTree := (.branch false t90531 [(2,t90532),(4,t90533),(7,t90534),(8,t90535)])
theorem t54447_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,8,0,0,2,5] [] [] t54447 = true := by
  dsimp only [t54447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90531_ok,t90532_ok,t90533_ok,t90534_ok,t90535_ok]
  decide +kernel
def t54446 : CertTree := (.branch false t90526 [(2,t90527),(5,t90528),(7,t90529),(8,t90530)])
theorem t54446_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,8,0,0,2,5] [] [] t54446 = true := by
  dsimp only [t54446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90526_ok,t90527_ok,t90528_ok,t90529_ok,t90530_ok]
  decide +kernel
def t54445 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t54445_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,8,0,0,2,5] [] [] t54445 = true := by
  decide +kernel
def t54444 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54444_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,0,0,2,5] [9] [] t54444 = true := by
  decide +kernel
def t54443 : CertTree := (.branch false t90521 [(2,t90522),(4,t90523),(6,t90524),(7,t90525)])
theorem t54443_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,0,9,2,5] [] [] t54443 = true := by
  dsimp only [t54443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90521_ok,t90522_ok,t90523_ok,t90524_ok,t90525_ok]
  decide +kernel
def t54442 : CertTree := (.branch false t90516 [(2,t90517),(4,t90518),(6,t90519),(8,t90520)])
theorem t54442_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,9,0,2,5] [] [] t54442 = true := by
  dsimp only [t54442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90516_ok,t90517_ok,t90518_ok,t90519_ok,t90520_ok]
  decide +kernel
def t54441 : CertTree := (.branch false t90511 [(2,t90512),(4,t90513),(7,t90514),(8,t90515)])
theorem t54441_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,9,0,0,2,5] [] [] t54441 = true := by
  dsimp only [t54441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90511_ok,t90512_ok,t90513_ok,t90514_ok,t90515_ok]
  decide +kernel
def t54440 : CertTree := (.branch false t90506 [(2,t90507),(6,t90508),(7,t90509),(8,t90510)])
theorem t54440_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,0,0,0,2,5] [] [] t54440 = true := by
  dsimp only [t54440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90506_ok,t90507_ok,t90508_ok,t90509_ok,t90510_ok]
  decide +kernel
def t54439 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t54439_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,0,0,0,2,5] [] [] t54439 = true := by
  decide +kernel
def t54438 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54438_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,0,0,2,5] [9] [] t54438 = true := by
  decide +kernel
def t54437 : CertTree := (.branch false t90501 [(2,t90502),(5,t90503),(6,t90504),(7,t90505)])
theorem t54437_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,0,9,2,5] [] [] t54437 = true := by
  dsimp only [t54437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90501_ok,t90502_ok,t90503_ok,t90504_ok,t90505_ok]
  decide +kernel
def t54436 : CertTree := (.branch false t90496 [(2,t90497),(5,t90498),(6,t90499),(8,t90500)])
theorem t54436_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,9,0,2,5] [] [] t54436 = true := by
  dsimp only [t54436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90496_ok,t90497_ok,t90498_ok,t90499_ok,t90500_ok]
  decide +kernel
def t54435 : CertTree := (.branch false t90491 [(2,t90492),(5,t90493),(7,t90494),(8,t90495)])
theorem t54435_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,9,0,0,2,5] [] [] t54435 = true := by
  dsimp only [t54435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90491_ok,t90492_ok,t90493_ok,t90494_ok,t90495_ok]
  decide +kernel
def t54434 : CertTree := (.branch false t90486 [(2,t90487),(6,t90488),(7,t90489),(8,t90490)])
theorem t54434_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,0,0,0,2,5] [] [] t54434 = true := by
  dsimp only [t54434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90486_ok,t90487_ok,t90488_ok,t90489_ok,t90490_ok]
  decide +kernel
def t54433 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t54433_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,0,0,0,2,5] [] [] t54433 = true := by
  decide +kernel
def t54432 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t54432_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,0,0,2,5] [9] [] t54432 = true := by
  decide +kernel
def t29051 : CertTree := (.branch false t54444 [(2,t54445),(4,t54446),(5,t54447),(7,t54448),(8,t54449)])
theorem t29051_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,0,0,2,5] [] [] t29051 = true := by
  dsimp only [t29051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54444_ok,t54445_ok,t54446_ok,t54447_ok,t54448_ok,t54449_ok]
  decide +kernel
def t29050 : CertTree := (.branch false t54438 [(2,t54439),(4,t54440),(6,t54441),(7,t54442),(8,t54443)])
theorem t29050_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,0,0,2,5] [] [] t29050 = true := by
  dsimp only [t29050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54438_ok,t54439_ok,t54440_ok,t54441_ok,t54442_ok,t54443_ok]
  decide +kernel
def t29049 : CertTree := (.branch false t54432 [(2,t54433),(5,t54434),(6,t54435),(7,t54436),(8,t54437)])
theorem t29049_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,0,0,2,5] [] [] t29049 = true := by
  dsimp only [t29049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54432_ok,t54433_ok,t54434_ok,t54435_ok,t54436_ok,t54437_ok]
  decide +kernel
def t29048 : CertTree := (.dual 10000 [(64,p 0x175d344f18a40c51852882942),(1019,p 0x5d74d13c62902946),(63,p 0x5d34d13c62902946),(128,p 0x2e9a289e2948),(382,p 0x2e8a279a2948),(446,p 0x9a279a314a),(382,p 0x2279a294a)] [])
theorem t29048_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,0,0,2,5] [] [] t29048 = true := by
  decide +kernel
end Pure12L85
