import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210233 : CertTree := (.conflictDup 4 6 8 10)
theorem t210233_ok : checkTreeNode 12 85 17 [1,2,12,8,10,11,6,7,16,5,4] [] [] t210233 = true := by
  decide +kernel
def t210232 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210232_ok : checkTreeNode 12 85 17 [1,2,12,8,10,11,6,7,0,5,4] [16] [] t210232 = true := by
  decide +kernel
def t208221 : CertTree := (.branch false t210232 [(8,t210233)])
theorem t208221_ok : checkTreeNode 12 85 16 [1,2,12,8,10,11,6,7,0,5,4] [] [] t208221 = true := by
  dsimp only [t208221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210232_ok,t210233_ok]
  decide +kernel
def t201850 : CertTree := (.advance 0 3 t208221)
theorem t201850_ok : checkTreeNode 12 85 15 [1,2,12,8,10,11,6,7,0,5,4] [] [] t201850 = true := by
  dsimp only [t201850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208221_ok]
  decide +kernel
def t201849 : CertTree := (.conflictDup 0 3 8 10)
theorem t201849_ok : checkTreeNode 12 85 15 [1,2,14,8,11,7,6,10,12,5,4] [] [] t201849 = true := by
  decide +kernel
def t201848 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201848_ok : checkTreeNode 12 85 15 [1,2,0,8,11,7,6,10,12,5,4] [14] [] t201848 = true := by
  decide +kernel
def t187319 : CertTree := (.conflictDup 1 3 8 10)
theorem t187319_ok : checkTreeNode 12 85 14 [1,2,13,7,11,12,8,6,10,5,4] [] [] t187319 = true := by
  decide +kernel
def t187318 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187318_ok : checkTreeNode 12 85 14 [1,2,0,7,11,12,8,6,10,5,4] [13] [] t187318 = true := by
  decide +kernel
def t187317 : CertTree := (.conflictDup 3 6 7 11)
theorem t187317_ok : checkTreeNode 12 85 14 [1,2,0,11,10,8,6,13,7,5,4] [] [] t187317 = true := by
  decide +kernel
def t187316 : CertTree := (.conflictDup 0 3 8 11)
theorem t187316_ok : checkTreeNode 12 85 14 [1,2,13,11,10,8,6,0,7,5,4] [] [] t187316 = true := by
  decide +kernel
def t187315 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187315_ok : checkTreeNode 12 85 14 [1,2,0,11,10,8,6,0,7,5,4] [13] [] t187315 = true := by
  decide +kernel
def t187314 : CertTree := (.conflictDup 3 6 7 11)
theorem t187314_ok : checkTreeNode 12 85 14 [1,2,0,10,11,8,6,13,7,5,4] [] [] t187314 = true := by
  decide +kernel
def t187313 : CertTree := (.conflictDup 0 3 8 11)
theorem t187313_ok : checkTreeNode 12 85 14 [1,2,13,10,11,8,6,0,7,5,4] [] [] t187313 = true := by
  decide +kernel
def t187312 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187312_ok : checkTreeNode 12 85 14 [1,2,0,10,11,8,6,0,7,5,4] [13] [] t187312 = true := by
  decide +kernel
def t187311 : CertTree := (.conflictDup 3 6 7 11)
theorem t187311_ok : checkTreeNode 12 85 14 [1,2,0,10,8,11,6,13,7,5,4] [] [] t187311 = true := by
  decide +kernel
def t187310 : CertTree := (.conflictDup 0 3 8 11)
theorem t187310_ok : checkTreeNode 12 85 14 [1,2,13,10,8,11,6,0,7,5,4] [] [] t187310 = true := by
  decide +kernel
def t187309 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187309_ok : checkTreeNode 12 85 14 [1,2,0,10,8,11,6,0,7,5,4] [13] [] t187309 = true := by
  decide +kernel
def t187308 : CertTree := (.conflictDup 3 6 7 11)
theorem t187308_ok : checkTreeNode 12 85 14 [1,2,0,8,10,11,6,13,7,5,4] [] [] t187308 = true := by
  decide +kernel
def t187307 : CertTree := (.conflictDup 0 3 8 11)
theorem t187307_ok : checkTreeNode 12 85 14 [1,2,13,8,10,11,6,0,7,5,4] [] [] t187307 = true := by
  decide +kernel
def t187306 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187306_ok : checkTreeNode 12 85 14 [1,2,0,8,10,11,6,0,7,5,4] [13] [] t187306 = true := by
  decide +kernel
def t187305 : CertTree := (.advance 1 3 t201850)
theorem t187305_ok : checkTreeNode 12 85 14 [1,2,12,8,10,11,6,7,0,5,4] [] [] t187305 = true := by
  dsimp only [t187305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201850_ok]
  decide +kernel
def t187304 : CertTree := (.branch false t201848 [(2,t201849)])
theorem t187304_ok : checkTreeNode 12 85 14 [1,2,0,8,11,7,6,10,12,5,4] [] [] t187304 = true := by
  dsimp only [t187304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201848_ok,t201849_ok]
  decide +kernel
def t159677 : CertTree := (.branch false t187318 [(2,t187319)])
theorem t159677_ok : checkTreeNode 12 85 13 [1,2,0,7,11,12,8,6,10,5,4] [] [] t159677 = true := by
  dsimp only [t159677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187318_ok,t187319_ok]
  decide +kernel
def t159676 : CertTree := (.conflictDup 2 4 8 11)
theorem t159676_ok : checkTreeNode 12 85 13 [1,2,12,7,11,0,8,6,10,5,4] [] [] t159676 = true := by
  decide +kernel
def t159675 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159675_ok : checkTreeNode 12 85 13 [1,2,0,7,11,0,8,6,10,5,4] [12] [] t159675 = true := by
  decide +kernel
def t159674 : CertTree := (.conflictDup 4 6 7 10)
theorem t159674_ok : checkTreeNode 12 85 13 [1,2,0,7,12,10,8,6,11,5,4] [] [] t159674 = true := by
  decide +kernel
def t159673 : CertTree := (.conflictDup 0 4 7 10)
theorem t159673_ok : checkTreeNode 12 85 13 [1,2,12,7,0,10,8,6,11,5,4] [] [] t159673 = true := by
  decide +kernel
def t159672 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159672_ok : checkTreeNode 12 85 13 [1,2,0,7,0,10,8,6,11,5,4] [12] [] t159672 = true := by
  decide +kernel
def t159671 : CertTree := (.conflictDup 4 6 8 11)
theorem t159671_ok : checkTreeNode 12 85 13 [1,2,0,7,10,11,8,6,12,5,4] [] [] t159671 = true := by
  decide +kernel
def t159670 : CertTree := (.conflictDup 1 3 6 8)
theorem t159670_ok : checkTreeNode 12 85 13 [1,2,12,7,10,11,8,6,0,5,4] [] [] t159670 = true := by
  decide +kernel
def t159669 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159669_ok : checkTreeNode 12 85 13 [1,2,0,7,10,11,8,6,0,5,4] [12] [] t159669 = true := by
  decide +kernel
def t159668 : CertTree := (.conflictDup 5 7 8 11)
theorem t159668_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,10,6,12,5,4] [] [] t159668 = true := by
  decide +kernel
def t159667 : CertTree := (.conflictDup 2 5 5 8)
theorem t159667_ok : checkTreeNode 12 85 13 [1,2,12,7,8,11,10,6,0,5,4] [] [] t159667 = true := by
  decide +kernel
def t159666 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159666_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,10,6,0,5,4] [12] [] t159666 = true := by
  decide +kernel
def t159665 : CertTree := (.conflictDup 5 7 7 10)
theorem t159665_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,12,6,11,5,4] [] [] t159665 = true := by
  decide +kernel
def t159664 : CertTree := (.conflictDup 0 4 7 10)
theorem t159664_ok : checkTreeNode 12 85 13 [1,2,12,7,8,10,0,6,11,5,4] [] [] t159664 = true := by
  decide +kernel
def t159663 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159663_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,0,6,11,5,4] [12] [] t159663 = true := by
  decide +kernel
def t159662 : CertTree := (.conflictDup 5 7 8 11)
theorem t159662_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,11,6,12,5,4] [] [] t159662 = true := by
  decide +kernel
def t159661 : CertTree := (.conflictDup 2 5 5 8)
theorem t159661_ok : checkTreeNode 12 85 13 [1,2,12,7,8,10,11,6,0,5,4] [] [] t159661 = true := by
  decide +kernel
def t159660 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159660_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,11,6,0,5,4] [12] [] t159660 = true := by
  decide +kernel
def t159659 : CertTree := (.branch false t187315 [(2,t187316),(7,t187317)])
theorem t159659_ok : checkTreeNode 12 85 13 [1,2,0,11,10,8,6,0,7,5,4] [] [] t159659 = true := by
  dsimp only [t159659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187315_ok,t187316_ok,t187317_ok]
  decide +kernel
def t159658 : CertTree := (.branch false t187312 [(2,t187313),(7,t187314)])
theorem t159658_ok : checkTreeNode 12 85 13 [1,2,0,10,11,8,6,0,7,5,4] [] [] t159658 = true := by
  dsimp only [t159658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187312_ok,t187313_ok,t187314_ok]
  decide +kernel
def t159657 : CertTree := (.branch false t187309 [(2,t187310),(7,t187311)])
theorem t159657_ok : checkTreeNode 12 85 13 [1,2,0,10,8,11,6,0,7,5,4] [] [] t159657 = true := by
  dsimp only [t159657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187309_ok,t187310_ok,t187311_ok]
  decide +kernel
def t159656 : CertTree := (.branch false t187306 [(2,t187307),(7,t187308)])
theorem t159656_ok : checkTreeNode 12 85 13 [1,2,0,8,10,11,6,0,7,5,4] [] [] t159656 = true := by
  dsimp only [t159656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187306_ok,t187307_ok,t187308_ok]
  decide +kernel
def t159655 : CertTree := (.conflictDup 4 7 7 10)
theorem t159655_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,6,7,12,5,4] [] [] t159655 = true := by
  decide +kernel
def t159654 : CertTree := (.conflictDup 2 4 5 8)
theorem t159654_ok : checkTreeNode 12 85 13 [1,2,12,11,8,10,6,7,0,5,4] [] [] t159654 = true := by
  decide +kernel
def t159653 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159653_ok : checkTreeNode 12 85 13 [1,2,0,11,8,10,6,7,0,5,4] [12] [] t159653 = true := by
  decide +kernel
def t159652 : CertTree := (.conflictDup 5 7 8 10)
theorem t159652_ok : checkTreeNode 12 85 13 [1,2,0,10,8,11,6,7,12,5,4] [] [] t159652 = true := by
  decide +kernel
def t159651 : CertTree := (.conflictDup 1 4 5 8)
theorem t159651_ok : checkTreeNode 12 85 13 [1,2,12,10,8,11,6,7,0,5,4] [] [] t159651 = true := by
  decide +kernel
def t159650 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159650_ok : checkTreeNode 12 85 13 [1,2,0,10,8,11,6,7,0,5,4] [12] [] t159650 = true := by
  decide +kernel
def t159649 : CertTree := (.conflictDup 4 6 8 11)
theorem t159649_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,6,7,12,5,4] [] [] t159649 = true := by
  decide +kernel
def t159648 : CertTree := (.conflictDup 0 4 5 8)
theorem t159648_ok : checkTreeNode 12 85 13 [1,2,12,8,11,10,6,7,0,5,4] [] [] t159648 = true := by
  decide +kernel
def t159647 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159647_ok : checkTreeNode 12 85 13 [1,2,0,8,11,10,6,7,0,5,4] [12] [] t159647 = true := by
  decide +kernel
def t159646 : CertTree := (.conflictDup 4 6 8 11)
theorem t159646_ok : checkTreeNode 12 85 13 [1,2,0,8,10,11,6,7,12,5,4] [] [] t159646 = true := by
  decide +kernel
def t159645 : CertTree := (.advance 6 8 t187305)
theorem t159645_ok : checkTreeNode 12 85 13 [1,2,12,8,10,11,6,7,0,5,4] [] [] t159645 = true := by
  dsimp only [t159645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187305_ok]
  decide +kernel
def t159644 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159644_ok : checkTreeNode 12 85 13 [1,2,0,8,10,11,6,7,0,5,4] [12] [] t159644 = true := by
  decide +kernel
def t159643 : CertTree := (.conflictDup 4 6 7 9)
theorem t159643_ok : checkTreeNode 12 85 13 [1,2,0,10,12,7,6,8,11,5,4] [] [] t159643 = true := by
  decide +kernel
def t159642 : CertTree := (.conflictDup 1 4 7 10)
theorem t159642_ok : checkTreeNode 12 85 13 [1,2,12,10,0,7,6,8,11,5,4] [] [] t159642 = true := by
  decide +kernel
def t159641 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159641_ok : checkTreeNode 12 85 13 [1,2,0,10,0,7,6,8,11,5,4] [12] [] t159641 = true := by
  decide +kernel
def t159640 : CertTree := (.conflictDup 4 7 8 11)
theorem t159640_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,6,10,12,5,4] [] [] t159640 = true := by
  decide +kernel
def t159639 : CertTree := (.conflictDup 2 4 5 8)
theorem t159639_ok : checkTreeNode 12 85 13 [1,2,12,11,8,7,6,10,0,5,4] [] [] t159639 = true := by
  decide +kernel
def t159638 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159638_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,6,10,0,5,4] [12] [] t159638 = true := by
  decide +kernel
def t159637 : CertTree := (.conflictDup 3 5 6 8)
theorem t159637_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,6,12,11,5,4] [] [] t159637 = true := by
  decide +kernel
def t159636 : CertTree := (.conflictDup 0 3 4 6)
theorem t159636_ok : checkTreeNode 12 85 13 [1,2,12,10,8,7,6,0,11,5,4] [] [] t159636 = true := by
  decide +kernel
def t159635 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159635_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,6,0,11,5,4] [12] [] t159635 = true := by
  decide +kernel
def t159634 : CertTree := (.conflictDup 4 7 8 11)
theorem t159634_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,6,11,12,5,4] [] [] t159634 = true := by
  decide +kernel
def t159633 : CertTree := (.conflictDup 1 4 5 8)
theorem t159633_ok : checkTreeNode 12 85 13 [1,2,12,10,8,7,6,11,0,5,4] [] [] t159633 = true := by
  decide +kernel
def t159632 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159632_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,6,11,0,5,4] [12] [] t159632 = true := by
  decide +kernel
def t159631 : CertTree := (.conflictDup 4 6 8 11)
theorem t159631_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,6,11,10,5,4] [] [] t159631 = true := by
  decide +kernel
def t159630 : CertTree := (.conflictDup 0 3 8 10)
theorem t159630_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,6,11,10,5,4] [] [] t159630 = true := by
  decide +kernel
def t159629 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159629_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,6,11,10,5,4] [12] [] t159629 = true := by
  decide +kernel
def t159628 : CertTree := (.advance 5 7 t187304)
theorem t159628_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,6,10,12,5,4] [] [] t159628 = true := by
  dsimp only [t159628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187304_ok]
  decide +kernel
def t159627 : CertTree := (.conflictDup 0 4 5 8)
theorem t159627_ok : checkTreeNode 12 85 13 [1,2,12,8,11,7,6,10,0,5,4] [] [] t159627 = true := by
  decide +kernel
def t159626 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159626_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,6,10,0,5,4] [12] [] t159626 = true := by
  decide +kernel
def t159625 : CertTree := (.conflictDup 4 7 7 9)
theorem t159625_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,6,12,11,5,4] [] [] t159625 = true := by
  decide +kernel
def t159624 : CertTree := (.conflictDup 2 4 8 11)
theorem t159624_ok : checkTreeNode 12 85 13 [1,2,12,8,10,7,6,0,11,5,4] [] [] t159624 = true := by
  decide +kernel
def t159623 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159623_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,6,0,11,5,4] [12] [] t159623 = true := by
  decide +kernel
def t121010 : CertTree := (.conflictDup 5 7 8 11)
theorem t121010_ok : checkTreeNode 12 85 12 [1,2,0,7,0,11,8,6,10,5,4] [] [] t121010 = true := by
  decide +kernel
def t121009 : CertTree := (.branch false t159675 [(2,t159676),(5,t159677)])
theorem t121009_ok : checkTreeNode 12 85 12 [1,2,0,7,11,0,8,6,10,5,4] [] [] t121009 = true := by
  dsimp only [t121009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159675_ok,t159676_ok,t159677_ok]
  decide +kernel
def t121008 : CertTree := (.conflictDup 0 4 7 10)
theorem t121008_ok : checkTreeNode 12 85 12 [1,2,11,7,0,0,8,6,10,5,4] [] [] t121008 = true := by
  decide +kernel
def t121007 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121007_ok : checkTreeNode 12 85 12 [1,2,0,7,0,0,8,6,10,5,4] [11] [] t121007 = true := by
  decide +kernel
def t121006 : CertTree := (.branch false t159672 [(2,t159673),(4,t159674)])
theorem t121006_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,8,6,11,5,4] [] [] t121006 = true := by
  dsimp only [t121006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159672_ok,t159673_ok,t159674_ok]
  decide +kernel
def t121005 : CertTree := (.conflictDup 3 5 5 7)
theorem t121005_ok : checkTreeNode 12 85 12 [1,2,0,7,11,10,8,6,0,5,4] [] [] t121005 = true := by
  decide +kernel
def t121004 : CertTree := (.conflictDup 0 3 6 8)
theorem t121004_ok : checkTreeNode 12 85 12 [1,2,11,7,0,10,8,6,0,5,4] [] [] t121004 = true := by
  decide +kernel
def t121003 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121003_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,8,6,0,5,4] [11] [] t121003 = true := by
  decide +kernel
def t121002 : CertTree := (.conflictDup 3 5 7 9)
theorem t121002_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,8,6,11,5,4] [] [] t121002 = true := by
  decide +kernel
def t121001 : CertTree := (.branch false t159669 [(2,t159670),(8,t159671)])
theorem t121001_ok : checkTreeNode 12 85 12 [1,2,0,7,10,11,8,6,0,5,4] [] [] t121001 = true := by
  dsimp only [t121001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159669_ok,t159670_ok,t159671_ok]
  decide +kernel
def t121000 : CertTree := (.conflictDup 0 3 6 8)
theorem t121000_ok : checkTreeNode 12 85 12 [1,2,11,7,10,0,8,6,0,5,4] [] [] t121000 = true := by
  decide +kernel
def t120999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120999_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,8,6,0,5,4] [11] [] t120999 = true := by
  decide +kernel
def t120998 : CertTree := (.conflictDup 5 7 8 11)
theorem t120998_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,11,6,10,5,4] [] [] t120998 = true := by
  decide +kernel
def t120997 : CertTree := (.conflictDup 4 6 8 11)
theorem t120997_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,0,6,10,5,4] [] [] t120997 = true := by
  decide +kernel
def t120996 : CertTree := (.conflictDup 0 4 7 10)
theorem t120996_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,0,6,10,5,4] [] [] t120996 = true := by
  decide +kernel
def t120995 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120995_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,0,6,10,5,4] [11] [] t120995 = true := by
  decide +kernel
def t120994 : CertTree := (.conflictDup 6 8 8 10)
theorem t120994_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,10,6,11,5,4] [] [] t120994 = true := by
  decide +kernel
def t120993 : CertTree := (.conflictDup 3 5 5 7)
theorem t120993_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,10,6,0,5,4] [] [] t120993 = true := by
  decide +kernel
def t120992 : CertTree := (.conflictDup 2 4 5 7)
theorem t120992_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,10,6,0,5,4] [] [] t120992 = true := by
  decide +kernel
def t120991 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120991_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,10,6,0,5,4] [11] [] t120991 = true := by
  decide +kernel
def t120990 : CertTree := (.conflictDup 3 5 7 9)
theorem t120990_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,0,6,11,5,4] [] [] t120990 = true := by
  decide +kernel
def t120989 : CertTree := (.conflictDup 3 5 6 8)
theorem t120989_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,11,6,0,5,4] [] [] t120989 = true := by
  decide +kernel
def t120988 : CertTree := (.conflictDup 2 4 4 6)
theorem t120988_ok : checkTreeNode 12 85 12 [1,2,11,7,10,8,0,6,0,5,4] [] [] t120988 = true := by
  decide +kernel
def t120987 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120987_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,0,6,0,5,4] [11] [] t120987 = true := by
  decide +kernel
def t120986 : CertTree := (.conflictDup 6 8 8 10)
theorem t120986_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,10,6,11,5,4] [] [] t120986 = true := by
  decide +kernel
def t120985 : CertTree := (.branch false t159666 [(2,t159667),(8,t159668)])
theorem t120985_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,10,6,0,5,4] [] [] t120985 = true := by
  dsimp only [t120985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159666_ok,t159667_ok,t159668_ok]
  decide +kernel
def t120984 : CertTree := (.dual 6 [(1,p 0x5ca4a04a4e4473143188)] [])
theorem t120984_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,10,6,0,5,4] [] [] t120984 = true := by
  decide +kernel
def t120983 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120983_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,10,6,0,5,4] [11] [] t120983 = true := by
  decide +kernel
def t120982 : CertTree := (.branch false t159663 [(2,t159664),(6,t159665)])
theorem t120982_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,0,6,11,5,4] [] [] t120982 = true := by
  dsimp only [t120982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159663_ok,t159664_ok,t159665_ok]
  decide +kernel
def t120981 : CertTree := (.branch false t159660 [(2,t159661),(8,t159662)])
theorem t120981_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,11,6,0,5,4] [] [] t120981 = true := by
  dsimp only [t120981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159660_ok,t159661_ok,t159662_ok]
  decide +kernel
def t120980 : CertTree := (.conflictDup 2 4 4 6)
theorem t120980_ok : checkTreeNode 12 85 12 [1,2,11,7,8,10,0,6,0,5,4] [] [] t120980 = true := by
  decide +kernel
def t120979 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120979_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,0,6,0,5,4] [11] [] t120979 = true := by
  decide +kernel
def t120978 : CertTree := (.conflictDup 4 6 7 9)
theorem t120978_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,6,11,7,5,4] [] [] t120978 = true := by
  decide +kernel
def t120977 : CertTree := (.advance 8 10 t159659)
theorem t120977_ok : checkTreeNode 12 85 12 [1,2,0,11,10,8,6,0,7,5,4] [] [] t120977 = true := by
  dsimp only [t120977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159659_ok]
  decide +kernel
def t120976 : CertTree := (.conflictDup 0 3 5 7)
theorem t120976_ok : checkTreeNode 12 85 12 [1,2,11,0,10,8,6,0,7,5,4] [] [] t120976 = true := by
  decide +kernel
def t120975 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t120975_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,6,0,7,5,4] [11] [] t120975 = true := by
  decide +kernel
def t120974 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120974_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,11,7,5,4] [] [] t120974 = true := by
  decide +kernel
def t120973 : CertTree := (.advance 8 10 t159658)
theorem t120973_ok : checkTreeNode 12 85 12 [1,2,0,10,11,8,6,0,7,5,4] [] [] t120973 = true := by
  dsimp only [t120973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159658_ok]
  decide +kernel
def t120972 : CertTree := (.conflictDup 0 3 5 7)
theorem t120972_ok : checkTreeNode 12 85 12 [1,2,11,10,0,8,6,0,7,5,4] [] [] t120972 = true := by
  decide +kernel
def t120971 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120971_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,0,7,5,4] [11] [] t120971 = true := by
  decide +kernel
def t120970 : CertTree := (.conflictDup 3 5 7 9)
theorem t120970_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,11,7,5,4] [] [] t120970 = true := by
  decide +kernel
def t120969 : CertTree := (.advance 8 10 t159657)
theorem t120969_ok : checkTreeNode 12 85 12 [1,2,0,10,8,11,6,0,7,5,4] [] [] t120969 = true := by
  dsimp only [t120969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159657_ok]
  decide +kernel
def t120968 : CertTree := (.dual 4 [(1,p 0x1321071e318a),(1,p 0x8420318c)] [])
theorem t120968_ok : checkTreeNode 12 85 12 [1,2,11,10,8,0,6,0,7,5,4] [] [] t120968 = true := by
  decide +kernel
def t120967 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120967_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,0,7,5,4] [11] [] t120967 = true := by
  decide +kernel
def t120966 : CertTree := (.conflictDup 3 5 7 9)
theorem t120966_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,6,11,7,5,4] [] [] t120966 = true := by
  decide +kernel
def t120965 : CertTree := (.advance 8 10 t159656)
theorem t120965_ok : checkTreeNode 12 85 12 [1,2,0,8,10,11,6,0,7,5,4] [] [] t120965 = true := by
  dsimp only [t120965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159656_ok]
  decide +kernel
def t120964 : CertTree := (.dual 9999 [(714,p 0x17290722398a),(2143,p 0x1121071e318a)] [])
theorem t120964_ok : checkTreeNode 12 85 12 [1,2,11,8,10,0,6,0,7,5,4] [] [] t120964 = true := by
  decide +kernel
def t120963 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120963_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,6,0,7,5,4] [11] [] t120963 = true := by
  decide +kernel
def t120962 : CertTree := (.conflictDup 4 6 7 9)
theorem t120962_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,6,7,11,5,4] [] [] t120962 = true := by
  decide +kernel
def t120961 : CertTree := (.conflictDup 3 5 5 8)
theorem t120961_ok : checkTreeNode 12 85 12 [1,2,0,11,10,8,6,7,0,5,4] [] [] t120961 = true := by
  decide +kernel
def t120960 : CertTree := (.conflictDup 1 3 6 8)
theorem t120960_ok : checkTreeNode 12 85 12 [1,2,11,0,10,8,6,7,0,5,4] [] [] t120960 = true := by
  decide +kernel
def t120959 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120959_ok : checkTreeNode 12 85 12 [1,2,0,0,10,8,6,7,0,5,4] [11] [] t120959 = true := by
  decide +kernel
def t120958 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120958_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,7,11,5,4] [] [] t120958 = true := by
  decide +kernel
def t120957 : CertTree := (.conflictDup 3 5 5 8)
theorem t120957_ok : checkTreeNode 12 85 12 [1,2,0,10,11,8,6,7,0,5,4] [] [] t120957 = true := by
  decide +kernel
def t120956 : CertTree := (.conflictDup 1 3 6 8)
theorem t120956_ok : checkTreeNode 12 85 12 [1,2,11,10,0,8,6,7,0,5,4] [] [] t120956 = true := by
  decide +kernel
def t120955 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120955_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,7,0,5,4] [11] [] t120955 = true := by
  decide +kernel
def t120954 : CertTree := (.conflictDup 4 6 8 11)
theorem t120954_ok : checkTreeNode 12 85 12 [1,2,0,0,8,11,6,7,10,5,4] [] [] t120954 = true := by
  decide +kernel
def t120953 : CertTree := (.conflictDup 3 5 8 11)
theorem t120953_ok : checkTreeNode 12 85 12 [1,2,0,11,8,0,6,7,10,5,4] [] [] t120953 = true := by
  decide +kernel
def t120952 : CertTree := (.conflictDup 1 3 6 8)
theorem t120952_ok : checkTreeNode 12 85 12 [1,2,11,0,8,0,6,7,10,5,4] [] [] t120952 = true := by
  decide +kernel
def t120951 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120951_ok : checkTreeNode 12 85 12 [1,2,0,0,8,0,6,7,10,5,4] [11] [] t120951 = true := by
  decide +kernel
def t120950 : CertTree := (.conflictDup 5 7 8 10)
theorem t120950_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,6,7,11,5,4] [] [] t120950 = true := by
  decide +kernel
def t120949 : CertTree := (.branch false t159653 [(2,t159654),(8,t159655)])
theorem t120949_ok : checkTreeNode 12 85 12 [1,2,0,11,8,10,6,7,0,5,4] [] [] t120949 = true := by
  dsimp only [t120949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159653_ok,t159654_ok,t159655_ok]
  decide +kernel
def t120948 : CertTree := (.conflictDup 1 3 6 8)
theorem t120948_ok : checkTreeNode 12 85 12 [1,2,11,0,8,10,6,7,0,5,4] [] [] t120948 = true := by
  decide +kernel
def t120947 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120947_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,6,7,0,5,4] [11] [] t120947 = true := by
  decide +kernel
def t120946 : CertTree := (.conflictDup 3 5 7 9)
theorem t120946_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,7,11,5,4] [] [] t120946 = true := by
  decide +kernel
def t120945 : CertTree := (.branch false t159650 [(2,t159651),(8,t159652)])
theorem t120945_ok : checkTreeNode 12 85 12 [1,2,0,10,8,11,6,7,0,5,4] [] [] t120945 = true := by
  dsimp only [t120945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159650_ok,t159651_ok,t159652_ok]
  decide +kernel
def t120944 : CertTree := (.conflictDup 1 3 6 8)
theorem t120944_ok : checkTreeNode 12 85 12 [1,2,11,10,8,0,6,7,0,5,4] [] [] t120944 = true := by
  decide +kernel
def t120943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120943_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,7,0,5,4] [11] [] t120943 = true := by
  decide +kernel
def t120942 : CertTree := (.conflictDup 5 7 8 10)
theorem t120942_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,6,7,11,5,4] [] [] t120942 = true := by
  decide +kernel
def t120941 : CertTree := (.branch false t159647 [(2,t159648),(8,t159649)])
theorem t120941_ok : checkTreeNode 12 85 12 [1,2,0,8,11,10,6,7,0,5,4] [] [] t120941 = true := by
  dsimp only [t120941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159647_ok,t159648_ok,t159649_ok]
  decide +kernel
def t120940 : CertTree := (.conflictDup 1 3 6 8)
theorem t120940_ok : checkTreeNode 12 85 12 [1,2,11,8,0,10,6,7,0,5,4] [] [] t120940 = true := by
  decide +kernel
def t120939 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120939_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,6,7,0,5,4] [11] [] t120939 = true := by
  decide +kernel
def t120938 : CertTree := (.conflictDup 3 5 7 9)
theorem t120938_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,6,7,11,5,4] [] [] t120938 = true := by
  decide +kernel
def t120937 : CertTree := (.branch false t159644 [(2,t159645),(8,t159646)])
theorem t120937_ok : checkTreeNode 12 85 12 [1,2,0,8,10,11,6,7,0,5,4] [] [] t120937 = true := by
  dsimp only [t120937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159644_ok,t159645_ok,t159646_ok]
  decide +kernel
def t120936 : CertTree := (.conflictDup 1 3 6 8)
theorem t120936_ok : checkTreeNode 12 85 12 [1,2,11,8,10,0,6,7,0,5,4] [] [] t120936 = true := by
  decide +kernel
def t120935 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120935_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,6,7,0,5,4] [11] [] t120935 = true := by
  decide +kernel
def t120934 : CertTree := (.dual 9 [(1,p 0xf24418820c2),(1,p 0xb1c318818c2)] [])
theorem t120934_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,6,8,11,5,4] [] [] t120934 = true := by
  decide +kernel
def t120933 : CertTree := (.conflictDup 3 5 5 8)
theorem t120933_ok : checkTreeNode 12 85 12 [1,2,0,11,10,7,6,8,0,5,4] [] [] t120933 = true := by
  decide +kernel
def t120932 : CertTree := (.conflictDup 0 3 6 8)
theorem t120932_ok : checkTreeNode 12 85 12 [1,2,11,0,10,7,6,8,0,5,4] [] [] t120932 = true := by
  decide +kernel
def t120931 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120931_ok : checkTreeNode 12 85 12 [1,2,0,0,10,7,6,8,0,5,4] [11] [] t120931 = true := by
  decide +kernel
def t120930 : CertTree := (.branch false t159641 [(2,t159642),(4,t159643)])
theorem t120930_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,6,8,11,5,4] [] [] t120930 = true := by
  dsimp only [t120930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159641_ok,t159642_ok,t159643_ok]
  decide +kernel
def t120929 : CertTree := (.conflictDup 3 5 5 8)
theorem t120929_ok : checkTreeNode 12 85 12 [1,2,0,10,11,7,6,8,0,5,4] [] [] t120929 = true := by
  decide +kernel
def t120928 : CertTree := (.conflictDup 0 3 6 8)
theorem t120928_ok : checkTreeNode 12 85 12 [1,2,11,10,0,7,6,8,0,5,4] [] [] t120928 = true := by
  decide +kernel
def t120927 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120927_ok : checkTreeNode 12 85 12 [1,2,0,10,0,7,6,8,0,5,4] [11] [] t120927 = true := by
  decide +kernel
def t120926 : CertTree := (.conflictDup 6 8 8 10)
theorem t120926_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,6,10,11,5,4] [] [] t120926 = true := by
  decide +kernel
def t120925 : CertTree := (.branch false t159638 [(2,t159639),(8,t159640)])
theorem t120925_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,6,10,0,5,4] [] [] t120925 = true := by
  dsimp only [t120925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159638_ok,t159639_ok,t159640_ok]
  decide +kernel
def t120924 : CertTree := (.conflictDup 1 3 5 7)
theorem t120924_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,6,10,0,5,4] [] [] t120924 = true := by
  decide +kernel
def t120923 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120923_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,6,10,0,5,4] [11] [] t120923 = true := by
  decide +kernel
def t120922 : CertTree := (.branch false t159635 [(2,t159636),(7,t159637)])
theorem t120922_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,6,0,11,5,4] [] [] t120922 = true := by
  dsimp only [t120922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159635_ok,t159636_ok,t159637_ok]
  decide +kernel
def t120921 : CertTree := (.branch false t159632 [(2,t159633),(8,t159634)])
theorem t120921_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,6,11,0,5,4] [] [] t120921 = true := by
  dsimp only [t120921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159632_ok,t159633_ok,t159634_ok]
  decide +kernel
def t120920 : CertTree := (.conflictDup 1 3 5 7)
theorem t120920_ok : checkTreeNode 12 85 12 [1,2,11,10,8,7,6,0,0,5,4] [] [] t120920 = true := by
  decide +kernel
def t120919 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120919_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,6,0,0,5,4] [11] [] t120919 = true := by
  decide +kernel
def t120918 : CertTree := (.branch false t159629 [(2,t159630),(4,t159631)])
theorem t120918_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,11,10,5,4] [] [] t120918 = true := by
  dsimp only [t120918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159629_ok,t159630_ok,t159631_ok]
  decide +kernel
def t120917 : CertTree := (.conflictDup 3 5 8 11)
theorem t120917_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,6,0,10,5,4] [] [] t120917 = true := by
  decide +kernel
def t120916 : CertTree := (.conflictDup 2 4 8 11)
theorem t120916_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,6,0,10,5,4] [] [] t120916 = true := by
  decide +kernel
def t120915 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120915_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,0,10,5,4] [11] [] t120915 = true := by
  decide +kernel
def t120914 : CertTree := (.conflictDup 6 8 8 10)
theorem t120914_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,10,11,5,4] [] [] t120914 = true := by
  decide +kernel
def t120913 : CertTree := (.branch false t159626 [(2,t159627),(8,t159628)])
theorem t120913_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,6,10,0,5,4] [] [] t120913 = true := by
  dsimp only [t120913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159626_ok,t159627_ok,t159628_ok]
  decide +kernel
def t120912 : CertTree := (.conflictDup 1 3 5 7)
theorem t120912_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,6,10,0,5,4] [] [] t120912 = true := by
  decide +kernel
def t120911 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120911_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,6,10,0,5,4] [11] [] t120911 = true := by
  decide +kernel
def t120910 : CertTree := (.branch false t159623 [(2,t159624),(7,t159625)])
theorem t120910_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,6,0,11,5,4] [] [] t120910 = true := by
  dsimp only [t120910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159623_ok,t159624_ok,t159625_ok]
  decide +kernel
def t120909 : CertTree := (.conflictDup 4 6 6 8)
theorem t120909_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,6,11,0,5,4] [] [] t120909 = true := by
  decide +kernel
def t120908 : CertTree := (.conflictDup 1 3 5 7)
theorem t120908_ok : checkTreeNode 12 85 12 [1,2,11,8,10,7,6,0,0,5,4] [] [] t120908 = true := by
  decide +kernel
def t120907 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120907_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,6,0,0,5,4] [11] [] t120907 = true := by
  decide +kernel
def t83730 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t83730_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,10,6,8,5,4] [] [] t83730 = true := by
  decide +kernel
def t83729 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t83729_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,0,6,8,5,4] [] [] t83729 = true := by
  decide +kernel
def t83728 : CertTree := (.conflictDup 3 5 8 11)
theorem t83728_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,0,6,8,5,4] [] [] t83728 = true := by
  decide +kernel
def t83727 : CertTree := (.conflictDup 2 4 8 11)
theorem t83727_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,0,6,8,5,4] [] [] t83727 = true := by
  decide +kernel
def t83726 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83726_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,0,6,8,5,4] [10] [] t83726 = true := by
  decide +kernel
def t83725 : CertTree := (.branch false t121007 [(2,t121008),(4,t121009),(5,t121010)])
theorem t83725_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,8,6,10,5,4] [] [] t83725 = true := by
  dsimp only [t83725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121007_ok,t121008_ok,t121009_ok,t121010_ok]
  decide +kernel
def t83724 : CertTree := (.branch false t121003 [(2,t121004),(4,t121005),(8,t121006)])
theorem t83724_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,8,6,0,5,4] [] [] t83724 = true := by
  dsimp only [t83724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121003_ok,t121004_ok,t121005_ok,t121006_ok]
  decide +kernel
def t83723 : CertTree := (.branch false t120999 [(2,t121000),(5,t121001),(8,t121002)])
theorem t83723_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,8,6,0,5,4] [] [] t83723 = true := by
  dsimp only [t83723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120999_ok,t121000_ok,t121001_ok,t121002_ok]
  decide +kernel
def t83722 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t83722_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,8,6,0,5,4] [] [] t83722 = true := by
  decide +kernel
def t83721 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t83721_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,8,6,0,5,4] [10] [] t83721 = true := by
  decide +kernel
def t83720 : CertTree := (.branch false t120995 [(2,t120996),(4,t120997),(6,t120998)])
theorem t83720_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,6,10,5,4] [] [] t83720 = true := by
  dsimp only [t83720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120995_ok,t120996_ok,t120997_ok,t120998_ok]
  decide +kernel
def t83719 : CertTree := (.branch false t120991 [(2,t120992),(4,t120993),(8,t120994)])
theorem t83719_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,10,6,0,5,4] [] [] t83719 = true := by
  dsimp only [t83719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120991_ok,t120992_ok,t120993_ok,t120994_ok]
  decide +kernel
def t83718 : CertTree := (.branch false t120987 [(2,t120988),(6,t120989),(8,t120990)])
theorem t83718_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,0,6,0,5,4] [] [] t83718 = true := by
  dsimp only [t83718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120987_ok,t120988_ok,t120989_ok,t120990_ok]
  decide +kernel
def t83717 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t83717_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,0,6,0,5,4] [] [] t83717 = true := by
  decide +kernel
def t83716 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83716_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,6,0,5,4] [10] [] t83716 = true := by
  decide +kernel
def t83715 : CertTree := (.conflictDup 3 5 8 10)
theorem t83715_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,0,6,10,5,4] [] [] t83715 = true := by
  decide +kernel
def t83714 : CertTree := (.branch false t120983 [(2,t120984),(5,t120985),(8,t120986)])
theorem t83714_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,10,6,0,5,4] [] [] t83714 = true := by
  dsimp only [t83714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120983_ok,t120984_ok,t120985_ok,t120986_ok]
  decide +kernel
def t83713 : CertTree := (.branch false t120979 [(2,t120980),(6,t120981),(8,t120982)])
theorem t83713_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,0,6,0,5,4] [] [] t83713 = true := by
  dsimp only [t83713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120979_ok,t120980_ok,t120981_ok,t120982_ok]
  decide +kernel
def t83712 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t83712_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,0,6,0,5,4] [] [] t83712 = true := by
  decide +kernel
def t83711 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83711_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,0,6,0,5,4] [10] [] t83711 = true := by
  decide +kernel
def t83710 : CertTree := (.conflictDup 6 8 8 11)
theorem t83710_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,10,7,5,4] [] [] t83710 = true := by
  decide +kernel
def t83709 : CertTree := (.branch false t120975 [(2,t120976),(3,t120977),(7,t120978)])
theorem t83709_ok : checkTreeNode 12 85 11 [1,2,0,0,10,8,6,0,7,5,4] [] [] t83709 = true := by
  dsimp only [t83709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120975_ok,t120976_ok,t120977_ok,t120978_ok]
  decide +kernel
def t83708 : CertTree := (.branch false t120971 [(2,t120972),(4,t120973),(7,t120974)])
theorem t83708_ok : checkTreeNode 12 85 11 [1,2,0,10,0,8,6,0,7,5,4] [] [] t83708 = true := by
  dsimp only [t83708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120971_ok,t120972_ok,t120973_ok,t120974_ok]
  decide +kernel
def t83707 : CertTree := (.conflictDup 1 3 8 10)
theorem t83707_ok : checkTreeNode 12 85 11 [1,2,10,0,0,8,6,0,7,5,4] [] [] t83707 = true := by
  decide +kernel
def t83706 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t83706_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,0,7,5,4] [10] [] t83706 = true := by
  decide +kernel
def t83705 : CertTree := (.conflictDup 6 8 8 11)
theorem t83705_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,10,7,5,4] [] [] t83705 = true := by
  decide +kernel
def t83704 : CertTree := (.conflictDup 5 7 8 11)
theorem t83704_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,6,0,7,5,4] [] [] t83704 = true := by
  decide +kernel
def t83703 : CertTree := (.branch false t120967 [(2,t120968),(5,t120969),(7,t120970)])
theorem t83703_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,6,0,7,5,4] [] [] t83703 = true := by
  dsimp only [t83703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120967_ok,t120968_ok,t120969_ok,t120970_ok]
  decide +kernel
def t83702 : CertTree := (.conflictDup 1 3 8 10)
theorem t83702_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,6,0,7,5,4] [] [] t83702 = true := by
  decide +kernel
def t83701 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t83701_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,0,7,5,4] [10] [] t83701 = true := by
  decide +kernel
def t83700 : CertTree := (.conflictDup 6 8 8 11)
theorem t83700_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,10,7,5,4] [] [] t83700 = true := by
  decide +kernel
def t83699 : CertTree := (.conflictDup 5 7 8 11)
theorem t83699_ok : checkTreeNode 12 85 11 [1,2,0,8,0,10,6,0,7,5,4] [] [] t83699 = true := by
  decide +kernel
def t83698 : CertTree := (.branch false t120963 [(2,t120964),(5,t120965),(7,t120966)])
theorem t83698_ok : checkTreeNode 12 85 11 [1,2,0,8,10,0,6,0,7,5,4] [] [] t83698 = true := by
  dsimp only [t83698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120963_ok,t120964_ok,t120965_ok,t120966_ok]
  decide +kernel
def t83697 : CertTree := (.conflictDup 1 3 8 10)
theorem t83697_ok : checkTreeNode 12 85 11 [1,2,10,8,0,0,6,0,7,5,4] [] [] t83697 = true := by
  decide +kernel
def t83696 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t83696_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,0,7,5,4] [10] [] t83696 = true := by
  decide +kernel
def t83695 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t83695_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,7,10,5,4] [] [] t83695 = true := by
  decide +kernel
def t83694 : CertTree := (.branch false t120959 [(2,t120960),(3,t120961),(8,t120962)])
theorem t83694_ok : checkTreeNode 12 85 11 [1,2,0,0,10,8,6,7,0,5,4] [] [] t83694 = true := by
  dsimp only [t83694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120959_ok,t120960_ok,t120961_ok,t120962_ok]
  decide +kernel
def t83693 : CertTree := (.branch false t120955 [(2,t120956),(4,t120957),(8,t120958)])
theorem t83693_ok : checkTreeNode 12 85 11 [1,2,0,10,0,8,6,7,0,5,4] [] [] t83693 = true := by
  dsimp only [t83693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120955_ok,t120956_ok,t120957_ok,t120958_ok]
  decide +kernel
def t83692 : CertTree := (.conflictDup 0 3 6 8)
theorem t83692_ok : checkTreeNode 12 85 11 [1,2,10,0,0,8,6,7,0,5,4] [] [] t83692 = true := by
  decide +kernel
def t83691 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t83691_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,7,0,5,4] [10] [] t83691 = true := by
  decide +kernel
def t83690 : CertTree := (.branch false t120951 [(2,t120952),(3,t120953),(5,t120954)])
theorem t83690_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,7,10,5,4] [] [] t83690 = true := by
  dsimp only [t83690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120951_ok,t120952_ok,t120953_ok,t120954_ok]
  decide +kernel
def t83689 : CertTree := (.branch false t120947 [(2,t120948),(3,t120949),(8,t120950)])
theorem t83689_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,6,7,0,5,4] [] [] t83689 = true := by
  dsimp only [t83689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120947_ok,t120948_ok,t120949_ok,t120950_ok]
  decide +kernel
def t83688 : CertTree := (.branch false t120943 [(2,t120944),(5,t120945),(8,t120946)])
theorem t83688_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,6,7,0,5,4] [] [] t83688 = true := by
  dsimp only [t83688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120943_ok,t120944_ok,t120945_ok,t120946_ok]
  decide +kernel
def t83687 : CertTree := (.conflictDup 0 3 6 8)
theorem t83687_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,6,7,0,5,4] [] [] t83687 = true := by
  decide +kernel
def t83686 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t83686_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,7,0,5,4] [10] [] t83686 = true := by
  decide +kernel
def t83685 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t83685_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,7,10,5,4] [] [] t83685 = true := by
  decide +kernel
def t83684 : CertTree := (.branch false t120939 [(2,t120940),(4,t120941),(8,t120942)])
theorem t83684_ok : checkTreeNode 12 85 11 [1,2,0,8,0,10,6,7,0,5,4] [] [] t83684 = true := by
  dsimp only [t83684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120939_ok,t120940_ok,t120941_ok,t120942_ok]
  decide +kernel
def t83683 : CertTree := (.branch false t120935 [(2,t120936),(5,t120937),(8,t120938)])
theorem t83683_ok : checkTreeNode 12 85 11 [1,2,0,8,10,0,6,7,0,5,4] [] [] t83683 = true := by
  dsimp only [t83683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120935_ok,t120936_ok,t120937_ok,t120938_ok]
  decide +kernel
def t83682 : CertTree := (.conflictDup 0 3 6 8)
theorem t83682_ok : checkTreeNode 12 85 11 [1,2,10,8,0,0,6,7,0,5,4] [] [] t83682 = true := by
  decide +kernel
def t83681 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t83681_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,6,7,0,5,4] [10] [] t83681 = true := by
  decide +kernel
def t83680 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t83680_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,6,8,10,5,4] [] [] t83680 = true := by
  decide +kernel
def t83679 : CertTree := (.branch false t120931 [(2,t120932),(3,t120933),(8,t120934)])
theorem t83679_ok : checkTreeNode 12 85 11 [1,2,0,0,10,7,6,8,0,5,4] [] [] t83679 = true := by
  dsimp only [t83679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120931_ok,t120932_ok,t120933_ok,t120934_ok]
  decide +kernel
def t83678 : CertTree := (.branch false t120927 [(2,t120928),(4,t120929),(8,t120930)])
theorem t83678_ok : checkTreeNode 12 85 11 [1,2,0,10,0,7,6,8,0,5,4] [] [] t83678 = true := by
  dsimp only [t83678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120927_ok,t120928_ok,t120929_ok,t120930_ok]
  decide +kernel
def t83677 : CertTree := (.conflictDup 0 3 5 7)
theorem t83677_ok : checkTreeNode 12 85 11 [1,2,10,0,0,7,6,8,0,5,4] [] [] t83677 = true := by
  decide +kernel
def t83676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t83676_ok : checkTreeNode 12 85 11 [1,2,0,0,0,7,6,8,0,5,4] [10] [] t83676 = true := by
  decide +kernel
def t83675 : CertTree := (.conflictDup 4 6 8 10)
theorem t83675_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,6,0,10,5,4] [] [] t83675 = true := by
  decide +kernel
def t83674 : CertTree := (.branch false t120923 [(2,t120924),(3,t120925),(8,t120926)])
theorem t83674_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,6,10,0,5,4] [] [] t83674 = true := by
  dsimp only [t83674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120923_ok,t120924_ok,t120925_ok,t120926_ok]
  decide +kernel
def t83673 : CertTree := (.branch false t120919 [(2,t120920),(7,t120921),(8,t120922)])
theorem t83673_ok : checkTreeNode 12 85 11 [1,2,0,10,8,7,6,0,0,5,4] [] [] t83673 = true := by
  dsimp only [t83673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120919_ok,t120920_ok,t120921_ok,t120922_ok]
  decide +kernel
def t83672 : CertTree := (.conflictDup 0 3 5 7)
theorem t83672_ok : checkTreeNode 12 85 11 [1,2,10,0,8,7,6,0,0,5,4] [] [] t83672 = true := by
  decide +kernel
def t83671 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83671_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,6,0,0,5,4] [10] [] t83671 = true := by
  decide +kernel
def t83670 : CertTree := (.branch false t120915 [(2,t120916),(4,t120917),(7,t120918)])
theorem t83670_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,6,0,10,5,4] [] [] t83670 = true := by
  dsimp only [t83670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120915_ok,t120916_ok,t120917_ok,t120918_ok]
  decide +kernel
def t83669 : CertTree := (.branch false t120911 [(2,t120912),(4,t120913),(8,t120914)])
theorem t83669_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,6,10,0,5,4] [] [] t83669 = true := by
  dsimp only [t83669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120911_ok,t120912_ok,t120913_ok,t120914_ok]
  decide +kernel
def t83668 : CertTree := (.branch false t120907 [(2,t120908),(7,t120909),(8,t120910)])
theorem t83668_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,6,0,0,5,4] [] [] t83668 = true := by
  dsimp only [t83668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120907_ok,t120908_ok,t120909_ok,t120910_ok]
  decide +kernel
def t83667 : CertTree := (.conflictDup 0 3 5 7)
theorem t83667_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,6,0,0,5,4] [] [] t83667 = true := by
  decide +kernel
def t83666 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83666_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,6,0,0,5,4] [10] [] t83666 = true := by
  decide +kernel
def t47727 : CertTree := (.branch false t83726 [(2,t83727),(4,t83728),(5,t83729),(6,t83730)])
theorem t47727_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,0,6,8,5,4] [] [] t47727 = true := by
  dsimp only [t47727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83726_ok,t83727_ok,t83728_ok,t83729_ok,t83730_ok]
  decide +kernel
def t47726 : CertTree := (.branch false t83721 [(2,t83722),(4,t83723),(5,t83724),(8,t83725)])
theorem t47726_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,6,0,5,4] [] [] t47726 = true := by
  dsimp only [t47726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83721_ok,t83722_ok,t83723_ok,t83724_ok,t83725_ok]
  decide +kernel
def t47725 : CertTree := (.branch false t83716 [(2,t83717),(4,t83718),(6,t83719),(8,t83720)])
theorem t47725_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,6,0,5,4] [] [] t47725 = true := by
  dsimp only [t47725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83716_ok,t83717_ok,t83718_ok,t83719_ok,t83720_ok]
  decide +kernel
def t47724 : CertTree := (.branch false t83711 [(2,t83712),(5,t83713),(6,t83714),(8,t83715)])
theorem t47724_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,6,0,5,4] [] [] t47724 = true := by
  dsimp only [t47724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83711_ok,t83712_ok,t83713_ok,t83714_ok,t83715_ok]
  decide +kernel
def t47723 : CertTree := (.branch false t83706 [(2,t83707),(3,t83708),(4,t83709),(7,t83710)])
theorem t47723_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,0,7,5,4] [] [] t47723 = true := by
  dsimp only [t47723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83706_ok,t83707_ok,t83708_ok,t83709_ok,t83710_ok]
  decide +kernel
def t47722 : CertTree := (.branch false t83701 [(2,t83702),(3,t83703),(5,t83704),(7,t83705)])
theorem t47722_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,0,7,5,4] [] [] t47722 = true := by
  dsimp only [t47722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83701_ok,t83702_ok,t83703_ok,t83704_ok,t83705_ok]
  decide +kernel
def t47721 : CertTree := (.branch false t83696 [(2,t83697),(4,t83698),(5,t83699),(7,t83700)])
theorem t47721_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,0,7,5,4] [] [] t47721 = true := by
  dsimp only [t47721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83696_ok,t83697_ok,t83698_ok,t83699_ok,t83700_ok]
  decide +kernel
def t47720 : CertTree := (.branch false t83691 [(2,t83692),(3,t83693),(4,t83694),(8,t83695)])
theorem t47720_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,7,0,5,4] [] [] t47720 = true := by
  dsimp only [t47720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83691_ok,t83692_ok,t83693_ok,t83694_ok,t83695_ok]
  decide +kernel
def t47719 : CertTree := (.branch false t83686 [(2,t83687),(3,t83688),(5,t83689),(8,t83690)])
theorem t47719_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,7,0,5,4] [] [] t47719 = true := by
  dsimp only [t47719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83686_ok,t83687_ok,t83688_ok,t83689_ok,t83690_ok]
  decide +kernel
def t47718 : CertTree := (.branch false t83681 [(2,t83682),(4,t83683),(5,t83684),(8,t83685)])
theorem t47718_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,6,7,0,5,4] [] [] t47718 = true := by
  dsimp only [t47718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83681_ok,t83682_ok,t83683_ok,t83684_ok,t83685_ok]
  decide +kernel
def t47717 : CertTree := (.branch false t83676 [(2,t83677),(3,t83678),(4,t83679),(8,t83680)])
theorem t47717_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,6,8,0,5,4] [] [] t47717 = true := by
  dsimp only [t47717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83676_ok,t83677_ok,t83678_ok,t83679_ok,t83680_ok]
  decide +kernel
def t47716 : CertTree := (.branch false t83671 [(2,t83672),(3,t83673),(7,t83674),(8,t83675)])
theorem t47716_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,6,0,0,5,4] [] [] t47716 = true := by
  dsimp only [t47716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83671_ok,t83672_ok,t83673_ok,t83674_ok,t83675_ok]
  decide +kernel
def t47715 : CertTree := (.branch false t83666 [(2,t83667),(4,t83668),(7,t83669),(8,t83670)])
theorem t47715_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,6,0,0,5,4] [] [] t47715 = true := by
  dsimp only [t47715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83666_ok,t83667_ok,t83668_ok,t83669_ok,t83670_ok]
  decide +kernel
def t24302 : CertTree := (.advance 9 11 t47727)
theorem t24302_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,6,8,5,4] [] [] t24302 = true := by
  dsimp only [t24302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47727_ok]
  decide +kernel
def t24301 : CertTree := (.advance 9 11 t47726)
theorem t24301_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,6,0,5,4] [] [] t24301 = true := by
  dsimp only [t24301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47726_ok]
  decide +kernel
def t24300 : CertTree := (.advance 9 11 t47725)
theorem t24300_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,6,0,5,4] [] [] t24300 = true := by
  dsimp only [t24300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47725_ok]
  decide +kernel
def t24299 : CertTree := (.advance 9 11 t47724)
theorem t24299_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,6,0,5,4] [] [] t24299 = true := by
  dsimp only [t24299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47724_ok]
  decide +kernel
def t24298 : CertTree := (.dual 3 [(1,p 0x2d292279a2948)] [])
theorem t24298_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,6,0,5,4] [] [] t24298 = true := by
  decide +kernel
def t24297 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24297_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,6,0,5,4] [8] [] t24297 = true := by
  decide +kernel
def t24296 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t24296_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,8,7,5,4] [] [] t24296 = true := by
  decide +kernel
def t24295 : CertTree := (.advance 9 11 t47723)
theorem t24295_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,0,7,5,4] [] [] t24295 = true := by
  dsimp only [t24295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47723_ok]
  decide +kernel
def t24294 : CertTree := (.advance 9 11 t47722)
theorem t24294_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,0,7,5,4] [] [] t24294 = true := by
  dsimp only [t24294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47722_ok]
  decide +kernel
def t24293 : CertTree := (.advance 9 11 t47721)
theorem t24293_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,0,7,5,4] [] [] t24293 = true := by
  dsimp only [t24293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47721_ok]
  decide +kernel
def t24292 : CertTree := (.dual 4 [(1,p 0x94a06962108),(3,p 0x6962108)] [])
theorem t24292_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,0,7,5,4] [] [] t24292 = true := by
  decide +kernel
def t24291 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t24291_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,0,7,5,4] [8] [] t24291 = true := by
  decide +kernel
def t24290 : CertTree := (.conflictDup 6 8 8 10)
theorem t24290_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,7,8,5,4] [] [] t24290 = true := by
  decide +kernel
def t24289 : CertTree := (.advance 9 11 t47720)
theorem t24289_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,7,0,5,4] [] [] t24289 = true := by
  dsimp only [t24289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47720_ok]
  decide +kernel
def t24288 : CertTree := (.advance 9 11 t47719)
theorem t24288_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,7,0,5,4] [] [] t24288 = true := by
  dsimp only [t24288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47719_ok]
  decide +kernel
def t24287 : CertTree := (.advance 9 11 t47718)
theorem t24287_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,7,0,5,4] [] [] t24287 = true := by
  dsimp only [t24287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47718_ok]
  decide +kernel
def t24286 : CertTree := (.dual 4 [(1,p 0x5c94a06962108),(3,p 0x6962108)] [])
theorem t24286_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,7,0,5,4] [] [] t24286 = true := by
  decide +kernel
def t24285 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t24285_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,7,0,5,4] [8] [] t24285 = true := by
  decide +kernel
def t24284 : CertTree := (.conflictDup 5 7 8 10)
theorem t24284_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,8,5,4] [] [] t24284 = true := by
  decide +kernel
def t24283 : CertTree := (.advance 9 11 t47717)
theorem t24283_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,8,0,5,4] [] [] t24283 = true := by
  dsimp only [t24283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47717_ok]
  decide +kernel
def t24282 : CertTree := (.advance 9 11 t47716)
theorem t24282_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,6,0,0,5,4] [] [] t24282 = true := by
  dsimp only [t24282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47716_ok]
  decide +kernel
def t24281 : CertTree := (.advance 9 11 t47715)
theorem t24281_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,6,0,0,5,4] [] [] t24281 = true := by
  dsimp only [t24281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47715_ok]
  decide +kernel
def t24280 : CertTree := (.dual 10000 [(909,p 0x5d321071a2908),(909,p 0x5d121071a2108),(1818,p 0x152108162108),(3637,p 0x2108162108),(1818,p 0x2108)] [])
theorem t24280_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,6,0,0,5,4] [] [] t24280 = true := by
  decide +kernel
def t24279 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t24279_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,6,0,0,5,4] [8] [] t24279 = true := by
  decide +kernel
def t11493 : CertTree := (.branch false t24297 [(2,t24298),(4,t24299),(5,t24300),(6,t24301),(8,t24302)])
theorem t11493_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,6,0,5,4] [] [] t11493 = true := by
  dsimp only [t11493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24297_ok,t24298_ok,t24299_ok,t24300_ok,t24301_ok,t24302_ok]
  decide +kernel
def t11492 : CertTree := (.conflictDup 1 3 9 11)
theorem t11492_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,6,0,5,4] [] [] t11492 = true := by
  decide +kernel
def t11491 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t11491_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,6,0,5,4] [7] [] t11491 = true := by
  decide +kernel
def t11490 : CertTree := (.branch false t24291 [(2,t24292),(3,t24293),(4,t24294),(5,t24295),(7,t24296)])
theorem t11490_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,7,5,4] [] [] t11490 = true := by
  dsimp only [t11490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24291_ok,t24292_ok,t24293_ok,t24294_ok,t24295_ok,t24296_ok]
  decide +kernel
def t11489 : CertTree := (.branch false t24285 [(2,t24286),(3,t24287),(4,t24288),(5,t24289),(8,t24290)])
theorem t11489_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,7,0,5,4] [] [] t11489 = true := by
  dsimp only [t11489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24285_ok,t24286_ok,t24287_ok,t24288_ok,t24289_ok,t24290_ok]
  decide +kernel
def t11488 : CertTree := (.branch false t24279 [(2,t24280),(3,t24281),(4,t24282),(7,t24283),(8,t24284)])
theorem t11488_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,0,0,5,4] [] [] t11488 = true := by
  dsimp only [t11488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24279_ok,t24280_ok,t24281_ok,t24282_ok,t24283_ok,t24284_ok]
  decide +kernel
end Pure12L85
