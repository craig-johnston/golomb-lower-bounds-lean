import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210848 : CertTree := (.conflictDup 5 8 8 10)
theorem t210848_ok : checkTreeNode 12 85 17 [4,1,14,11,7,10,3,9,16,6,2] [] [] t210848 = true := by
  decide +kernel
def t210847 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210847_ok : checkTreeNode 12 85 17 [4,1,14,11,7,10,3,9,0,6,2] [16] [] t210847 = true := by
  decide +kernel
def t210058 : CertTree := (.branch false t210847 [(8,t210848)])
theorem t210058_ok : checkTreeNode 12 85 16 [4,1,14,11,7,10,3,9,0,6,2] [] [] t210058 = true := by
  dsimp only [t210058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210847_ok,t210848_ok]
  decide +kernel
def t207584 : CertTree := (.conflictDup 3 5 7 9)
theorem t207584_ok : checkTreeNode 12 85 15 [4,1,0,11,10,9,3,14,7,6,2] [] [] t207584 = true := by
  decide +kernel
def t207583 : CertTree := (.conflictDup 1 3 8 11)
theorem t207583_ok : checkTreeNode 12 85 15 [4,1,14,11,10,9,3,0,7,6,2] [] [] t207583 = true := by
  decide +kernel
def t207582 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207582_ok : checkTreeNode 12 85 15 [4,1,0,11,10,9,3,0,7,6,2] [14] [] t207582 = true := by
  decide +kernel
def t207581 : CertTree := (.conflictDup 3 5 7 9)
theorem t207581_ok : checkTreeNode 12 85 15 [4,1,0,10,11,9,3,14,7,6,2] [] [] t207581 = true := by
  decide +kernel
def t207580 : CertTree := (.conflictDup 1 3 8 11)
theorem t207580_ok : checkTreeNode 12 85 15 [4,1,14,10,11,9,3,0,7,6,2] [] [] t207580 = true := by
  decide +kernel
def t207579 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207579_ok : checkTreeNode 12 85 15 [4,1,0,10,11,9,3,0,7,6,2] [14] [] t207579 = true := by
  decide +kernel
def t207578 : CertTree := (.conflictDup 3 5 8 10)
theorem t207578_ok : checkTreeNode 12 85 15 [4,1,12,11,9,0,3,7,14,6,2] [] [] t207578 = true := by
  decide +kernel
def t207577 : CertTree := (.conflictDup 1 4 5 8)
theorem t207577_ok : checkTreeNode 12 85 15 [4,1,12,11,9,14,3,7,0,6,2] [] [] t207577 = true := by
  decide +kernel
def t207576 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207576_ok : checkTreeNode 12 85 15 [4,1,12,11,9,0,3,7,0,6,2] [14] [] t207576 = true := by
  decide +kernel
def t207575 : CertTree := (.conflictDup 1 4 8 11)
theorem t207575_ok : checkTreeNode 12 85 15 [4,1,12,9,11,0,3,7,14,6,2] [] [] t207575 = true := by
  decide +kernel
def t207574 : CertTree := (.conflictDup 0 3 5 7)
theorem t207574_ok : checkTreeNode 12 85 15 [4,1,12,9,11,14,3,7,0,6,2] [] [] t207574 = true := by
  decide +kernel
def t207573 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207573_ok : checkTreeNode 12 85 15 [4,1,12,9,11,0,3,7,0,6,2] [14] [] t207573 = true := by
  decide +kernel
def t207572 : CertTree := (.conflictDup 5 8 8 11)
theorem t207572_ok : checkTreeNode 12 85 15 [4,1,0,11,7,10,3,9,14,6,2] [] [] t207572 = true := by
  decide +kernel
def t207571 : CertTree := (.advance 1 3 t210058)
theorem t207571_ok : checkTreeNode 12 85 15 [4,1,14,11,7,10,3,9,0,6,2] [] [] t207571 = true := by
  dsimp only [t207571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210058_ok]
  decide +kernel
def t207570 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207570_ok : checkTreeNode 12 85 15 [4,1,0,11,7,10,3,9,0,6,2] [14] [] t207570 = true := by
  decide +kernel
def t207569 : CertTree := (.conflictDup 5 8 8 11)
theorem t207569_ok : checkTreeNode 12 85 15 [4,1,0,11,7,9,3,10,14,6,2] [] [] t207569 = true := by
  decide +kernel
def t207568 : CertTree := (.conflictDup 0 3 4 7)
theorem t207568_ok : checkTreeNode 12 85 15 [4,1,14,11,7,9,3,10,0,6,2] [] [] t207568 = true := by
  decide +kernel
def t207567 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207567_ok : checkTreeNode 12 85 15 [4,1,0,11,7,9,3,10,0,6,2] [14] [] t207567 = true := by
  decide +kernel
def t200681 : CertTree := (.branch false t207582 [(2,t207583),(7,t207584)])
theorem t200681_ok : checkTreeNode 12 85 14 [4,1,0,11,10,9,3,0,7,6,2] [] [] t200681 = true := by
  dsimp only [t200681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207582_ok,t207583_ok,t207584_ok]
  decide +kernel
def t200680 : CertTree := (.branch false t207579 [(2,t207580),(7,t207581)])
theorem t200680_ok : checkTreeNode 12 85 14 [4,1,0,10,11,9,3,0,7,6,2] [] [] t200680 = true := by
  dsimp only [t200680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207579_ok,t207580_ok,t207581_ok]
  decide +kernel
def t200679 : CertTree := (.conflictDup 4 6 8 11)
theorem t200679_ok : checkTreeNode 12 85 14 [4,1,0,11,9,12,3,7,13,6,2] [] [] t200679 = true := by
  decide +kernel
def t200678 : CertTree := (.conflictDup 2 4 4 7)
theorem t200678_ok : checkTreeNode 12 85 14 [4,1,13,11,9,12,3,7,0,6,2] [] [] t200678 = true := by
  decide +kernel
def t200677 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200677_ok : checkTreeNode 12 85 14 [4,1,0,11,9,12,3,7,0,6,2] [13] [] t200677 = true := by
  decide +kernel
def t200676 : CertTree := (.branch false t207576 [(5,t207577),(8,t207578)])
theorem t200676_ok : checkTreeNode 12 85 14 [4,1,12,11,9,0,3,7,0,6,2] [] [] t200676 = true := by
  dsimp only [t200676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207576_ok,t207577_ok,t207578_ok]
  decide +kernel
def t200675 : CertTree := (.conflictDup 4 7 7 10)
theorem t200675_ok : checkTreeNode 12 85 14 [4,1,0,9,11,12,3,7,13,6,2] [] [] t200675 = true := by
  decide +kernel
def t200674 : CertTree := (.conflictDup 2 4 5 8)
theorem t200674_ok : checkTreeNode 12 85 14 [4,1,13,9,11,12,3,7,0,6,2] [] [] t200674 = true := by
  decide +kernel
def t200673 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200673_ok : checkTreeNode 12 85 14 [4,1,0,9,11,12,3,7,0,6,2] [13] [] t200673 = true := by
  decide +kernel
def t200672 : CertTree := (.branch false t207573 [(5,t207574),(8,t207575)])
theorem t200672_ok : checkTreeNode 12 85 14 [4,1,12,9,11,0,3,7,0,6,2] [] [] t200672 = true := by
  dsimp only [t200672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207573_ok,t207574_ok,t207575_ok]
  decide +kernel
def t200671 : CertTree := (.conflictDup 3 6 7 11)
theorem t200671_ok : checkTreeNode 12 85 14 [4,1,0,12,11,7,3,13,9,6,2] [] [] t200671 = true := by
  decide +kernel
def t200670 : CertTree := (.conflictDup 0 3 4 6)
theorem t200670_ok : checkTreeNode 12 85 14 [4,1,13,12,11,7,3,0,9,6,2] [] [] t200670 = true := by
  decide +kernel
def t200669 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200669_ok : checkTreeNode 12 85 14 [4,1,0,12,11,7,3,0,9,6,2] [13] [] t200669 = true := by
  decide +kernel
def t200668 : CertTree := (.conflictDup 3 6 7 11)
theorem t200668_ok : checkTreeNode 12 85 14 [4,1,0,11,12,7,3,13,9,6,2] [] [] t200668 = true := by
  decide +kernel
def t200667 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t200667_ok : checkTreeNode 12 85 14 [4,1,13,11,12,7,3,0,9,6,2] [] [] t200667 = true := by
  decide +kernel
def t200666 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200666_ok : checkTreeNode 12 85 14 [4,1,0,11,12,7,3,0,9,6,2] [13] [] t200666 = true := by
  decide +kernel
def t200665 : CertTree := (.conflictDup 4 7 8 10)
theorem t200665_ok : checkTreeNode 12 85 14 [4,1,0,11,9,7,3,12,13,6,2] [] [] t200665 = true := by
  decide +kernel
def t200664 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t200664_ok : checkTreeNode 12 85 14 [4,1,13,11,9,7,3,12,0,6,2] [] [] t200664 = true := by
  decide +kernel
def t200663 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200663_ok : checkTreeNode 12 85 14 [4,1,0,11,9,7,3,12,0,6,2] [13] [] t200663 = true := by
  decide +kernel
def t200662 : CertTree := (.conflictDup 3 6 7 10)
theorem t200662_ok : checkTreeNode 12 85 14 [4,1,0,9,13,7,3,12,11,6,2] [] [] t200662 = true := by
  decide +kernel
def t200661 : CertTree := (.conflictDup 1 4 7 9)
theorem t200661_ok : checkTreeNode 12 85 14 [4,1,13,9,0,7,3,12,11,6,2] [] [] t200661 = true := by
  decide +kernel
def t200660 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200660_ok : checkTreeNode 12 85 14 [4,1,0,9,0,7,3,12,11,6,2] [13] [] t200660 = true := by
  decide +kernel
def t200659 : CertTree := (.conflictDup 4 6 8 11)
theorem t200659_ok : checkTreeNode 12 85 14 [4,1,0,9,13,7,3,11,12,6,2] [] [] t200659 = true := by
  decide +kernel
def t200658 : CertTree := (.conflictDup 0 3 8 10)
theorem t200658_ok : checkTreeNode 12 85 14 [4,1,13,9,0,7,3,11,12,6,2] [] [] t200658 = true := by
  decide +kernel
def t200657 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200657_ok : checkTreeNode 12 85 14 [4,1,0,9,0,7,3,11,12,6,2] [13] [] t200657 = true := by
  decide +kernel
def t200656 : CertTree := (.conflictDup 4 7 8 11)
theorem t200656_ok : checkTreeNode 12 85 14 [4,1,0,9,11,7,3,12,13,6,2] [] [] t200656 = true := by
  decide +kernel
def t200655 : CertTree := (.conflictDup 2 4 5 8)
theorem t200655_ok : checkTreeNode 12 85 14 [4,1,13,9,11,7,3,12,0,6,2] [] [] t200655 = true := by
  decide +kernel
def t200654 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200654_ok : checkTreeNode 12 85 14 [4,1,0,9,11,7,3,12,0,6,2] [13] [] t200654 = true := by
  decide +kernel
def t200653 : CertTree := (.branch false t207570 [(2,t207571),(8,t207572)])
theorem t200653_ok : checkTreeNode 12 85 14 [4,1,0,11,7,10,3,9,0,6,2] [] [] t200653 = true := by
  dsimp only [t200653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207570_ok,t207571_ok,t207572_ok]
  decide +kernel
def t200652 : CertTree := (.conflictDup 4 7 8 11)
theorem t200652_ok : checkTreeNode 12 85 14 [4,1,0,10,7,11,3,9,13,6,2] [] [] t200652 = true := by
  decide +kernel
def t200651 : CertTree := (.conflictDup 2 4 5 8)
theorem t200651_ok : checkTreeNode 12 85 14 [4,1,13,10,7,11,3,9,0,6,2] [] [] t200651 = true := by
  decide +kernel
def t200650 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200650_ok : checkTreeNode 12 85 14 [4,1,0,10,7,11,3,9,0,6,2] [13] [] t200650 = true := by
  decide +kernel
def t200649 : CertTree := (.branch false t207567 [(2,t207568),(8,t207569)])
theorem t200649_ok : checkTreeNode 12 85 14 [4,1,0,11,7,9,3,10,0,6,2] [] [] t200649 = true := by
  dsimp only [t200649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207567_ok,t207568_ok,t207569_ok]
  decide +kernel
def t200648 : CertTree := (.conflictDup 4 7 8 10)
theorem t200648_ok : checkTreeNode 12 85 14 [4,1,0,10,7,9,3,11,13,6,2] [] [] t200648 = true := by
  decide +kernel
def t200647 : CertTree := (.conflictDup 1 3 6 8)
theorem t200647_ok : checkTreeNode 12 85 14 [4,1,13,10,7,9,3,11,0,6,2] [] [] t200647 = true := by
  decide +kernel
def t200646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200646_ok : checkTreeNode 12 85 14 [4,1,0,10,7,9,3,11,0,6,2] [13] [] t200646 = true := by
  decide +kernel
def t200645 : CertTree := (.conflictDup 4 7 7 9)
theorem t200645_ok : checkTreeNode 12 85 14 [4,1,9,0,7,13,3,12,11,6,2] [] [] t200645 = true := by
  decide +kernel
def t200644 : CertTree := (.conflictDup 2 5 7 10)
theorem t200644_ok : checkTreeNode 12 85 14 [4,1,9,13,7,0,3,12,11,6,2] [] [] t200644 = true := by
  decide +kernel
def t200643 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200643_ok : checkTreeNode 12 85 14 [4,1,9,0,7,0,3,12,11,6,2] [13] [] t200643 = true := by
  decide +kernel
def t200642 : CertTree := (.conflictDup 1 4 8 11)
theorem t200642_ok : checkTreeNode 12 85 14 [4,1,9,11,7,0,3,12,13,6,2] [] [] t200642 = true := by
  decide +kernel
def t200641 : CertTree := (.conflictDup 1 5 5 8)
theorem t200641_ok : checkTreeNode 12 85 14 [4,1,9,11,7,13,3,12,0,6,2] [] [] t200641 = true := by
  decide +kernel
def t200640 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200640_ok : checkTreeNode 12 85 14 [4,1,9,11,7,0,3,12,0,6,2] [13] [] t200640 = true := by
  decide +kernel
def t184573 : CertTree := (.advance 8 10 t200681)
theorem t184573_ok : checkTreeNode 12 85 13 [4,1,0,11,10,9,3,0,7,6,2] [] [] t184573 = true := by
  dsimp only [t184573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200681_ok]
  decide +kernel
def t184572 : CertTree := (.advance 8 10 t200680)
theorem t184572_ok : checkTreeNode 12 85 13 [4,1,0,10,11,9,3,0,7,6,2] [] [] t184572 = true := by
  dsimp only [t184572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200680_ok]
  decide +kernel
def t184571 : CertTree := (.conflictDup 6 8 8 11)
theorem t184571_ok : checkTreeNode 12 85 13 [4,1,0,10,9,11,3,12,7,6,2] [] [] t184571 = true := by
  decide +kernel
def t184570 : CertTree := (.conflictDup 1 3 8 10)
theorem t184570_ok : checkTreeNode 12 85 13 [4,1,12,10,9,11,3,0,7,6,2] [] [] t184570 = true := by
  decide +kernel
def t184569 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184569_ok : checkTreeNode 12 85 13 [4,1,0,10,9,11,3,0,7,6,2] [12] [] t184569 = true := by
  decide +kernel
def t184568 : CertTree := (.conflictDup 6 8 8 11)
theorem t184568_ok : checkTreeNode 12 85 13 [4,1,0,9,10,11,3,12,7,6,2] [] [] t184568 = true := by
  decide +kernel
def t184567 : CertTree := (.conflictDup 1 3 8 10)
theorem t184567_ok : checkTreeNode 12 85 13 [4,1,12,9,10,11,3,0,7,6,2] [] [] t184567 = true := by
  decide +kernel
def t184566 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184566_ok : checkTreeNode 12 85 13 [4,1,0,9,10,11,3,0,7,6,2] [12] [] t184566 = true := by
  decide +kernel
def t184565 : CertTree := (.conflictDup 4 6 8 11)
theorem t184565_ok : checkTreeNode 12 85 13 [4,1,0,0,9,11,3,7,12,6,2] [] [] t184565 = true := by
  decide +kernel
def t184564 : CertTree := (.conflictDup 3 5 5 8)
theorem t184564_ok : checkTreeNode 12 85 13 [4,1,0,12,9,11,3,7,0,6,2] [] [] t184564 = true := by
  decide +kernel
def t184563 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t184563_ok : checkTreeNode 12 85 13 [4,1,12,0,9,11,3,7,0,6,2] [] [] t184563 = true := by
  decide +kernel
def t184562 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184562_ok : checkTreeNode 12 85 13 [4,1,0,0,9,11,3,7,0,6,2] [12] [] t184562 = true := by
  decide +kernel
def t184561 : CertTree := (.conflictDup 3 5 8 11)
theorem t184561_ok : checkTreeNode 12 85 13 [4,1,0,11,9,0,3,7,12,6,2] [] [] t184561 = true := by
  decide +kernel
def t184560 : CertTree := (.branch false t200677 [(2,t200678),(8,t200679)])
theorem t184560_ok : checkTreeNode 12 85 13 [4,1,0,11,9,12,3,7,0,6,2] [] [] t184560 = true := by
  dsimp only [t184560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200677_ok,t200678_ok,t200679_ok]
  decide +kernel
def t184559 : CertTree := (.advance 1 3 t200676)
theorem t184559_ok : checkTreeNode 12 85 13 [4,1,12,11,9,0,3,7,0,6,2] [] [] t184559 = true := by
  dsimp only [t184559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200676_ok]
  decide +kernel
def t184558 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t184558_ok : checkTreeNode 12 85 13 [4,1,0,11,9,0,3,7,0,6,2] [12] [] t184558 = true := by
  decide +kernel
def t184557 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t184557_ok : checkTreeNode 12 85 13 [4,1,0,9,0,11,3,7,12,6,2] [] [] t184557 = true := by
  decide +kernel
def t184556 : CertTree := (.conflictDup 3 5 5 8)
theorem t184556_ok : checkTreeNode 12 85 13 [4,1,0,9,12,11,3,7,0,6,2] [] [] t184556 = true := by
  decide +kernel
def t184555 : CertTree := (.conflictDup 2 4 5 8)
theorem t184555_ok : checkTreeNode 12 85 13 [4,1,12,9,0,11,3,7,0,6,2] [] [] t184555 = true := by
  decide +kernel
def t184554 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184554_ok : checkTreeNode 12 85 13 [4,1,0,9,0,11,3,7,0,6,2] [12] [] t184554 = true := by
  decide +kernel
def t184553 : CertTree := (.conflictDup 3 5 8 11)
theorem t184553_ok : checkTreeNode 12 85 13 [4,1,0,9,11,0,3,7,12,6,2] [] [] t184553 = true := by
  decide +kernel
def t184552 : CertTree := (.branch false t200673 [(2,t200674),(8,t200675)])
theorem t184552_ok : checkTreeNode 12 85 13 [4,1,0,9,11,12,3,7,0,6,2] [] [] t184552 = true := by
  dsimp only [t184552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200673_ok,t200674_ok,t200675_ok]
  decide +kernel
def t184551 : CertTree := (.advance 1 3 t200672)
theorem t184551_ok : checkTreeNode 12 85 13 [4,1,12,9,11,0,3,7,0,6,2] [] [] t184551 = true := by
  dsimp only [t184551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200672_ok]
  decide +kernel
def t184550 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t184550_ok : checkTreeNode 12 85 13 [4,1,0,9,11,0,3,7,0,6,2] [12] [] t184550 = true := by
  decide +kernel
def t184549 : CertTree := (.conflictDup 6 8 8 10)
theorem t184549_ok : checkTreeNode 12 85 13 [4,1,0,0,11,7,3,12,9,6,2] [] [] t184549 = true := by
  decide +kernel
def t184548 : CertTree := (.branch false t200669 [(2,t200670),(7,t200671)])
theorem t184548_ok : checkTreeNode 12 85 13 [4,1,0,12,11,7,3,0,9,6,2] [] [] t184548 = true := by
  dsimp only [t184548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200669_ok,t200670_ok,t200671_ok]
  decide +kernel
def t184547 : CertTree := (.conflictDup 0 3 8 11)
theorem t184547_ok : checkTreeNode 12 85 13 [4,1,12,0,11,7,3,0,9,6,2] [] [] t184547 = true := by
  decide +kernel
def t184546 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t184546_ok : checkTreeNode 12 85 13 [4,1,0,0,11,7,3,0,9,6,2] [12] [] t184546 = true := by
  decide +kernel
def t184545 : CertTree := (.conflictDup 6 8 8 10)
theorem t184545_ok : checkTreeNode 12 85 13 [4,1,0,11,0,7,3,12,9,6,2] [] [] t184545 = true := by
  decide +kernel
def t184544 : CertTree := (.branch false t200666 [(2,t200667),(7,t200668)])
theorem t184544_ok : checkTreeNode 12 85 13 [4,1,0,11,12,7,3,0,9,6,2] [] [] t184544 = true := by
  dsimp only [t184544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200666_ok,t200667_ok,t200668_ok]
  decide +kernel
def t184543 : CertTree := (.conflictDup 0 3 8 11)
theorem t184543_ok : checkTreeNode 12 85 13 [4,1,12,11,0,7,3,0,9,6,2] [] [] t184543 = true := by
  decide +kernel
def t184542 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184542_ok : checkTreeNode 12 85 13 [4,1,0,11,0,7,3,0,9,6,2] [12] [] t184542 = true := by
  decide +kernel
def t184541 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t184541_ok : checkTreeNode 12 85 13 [4,1,0,0,9,7,3,11,12,6,2] [] [] t184541 = true := by
  decide +kernel
def t184540 : CertTree := (.conflictDup 3 5 5 8)
theorem t184540_ok : checkTreeNode 12 85 13 [4,1,0,12,9,7,3,11,0,6,2] [] [] t184540 = true := by
  decide +kernel
def t184539 : CertTree := (.dual 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] [])
theorem t184539_ok : checkTreeNode 12 85 13 [4,1,12,0,9,7,3,11,0,6,2] [] [] t184539 = true := by
  decide +kernel
def t184538 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184538_ok : checkTreeNode 12 85 13 [4,1,0,0,9,7,3,11,0,6,2] [12] [] t184538 = true := by
  decide +kernel
def t184537 : CertTree := (.conflictDup 3 5 8 11)
theorem t184537_ok : checkTreeNode 12 85 13 [4,1,0,11,9,7,3,0,12,6,2] [] [] t184537 = true := by
  decide +kernel
def t184536 : CertTree := (.branch false t200663 [(2,t200664),(8,t200665)])
theorem t184536_ok : checkTreeNode 12 85 13 [4,1,0,11,9,7,3,12,0,6,2] [] [] t184536 = true := by
  dsimp only [t184536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200663_ok,t200664_ok,t200665_ok]
  decide +kernel
def t184535 : CertTree := (.dual 2 [(1,p 0xaa2420e)] [])
theorem t184535_ok : checkTreeNode 12 85 13 [4,1,12,11,9,7,3,0,0,6,2] [] [] t184535 = true := by
  decide +kernel
def t184534 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184534_ok : checkTreeNode 12 85 13 [4,1,0,11,9,7,3,0,0,6,2] [12] [] t184534 = true := by
  decide +kernel
def t184533 : CertTree := (.branch false t200660 [(2,t200661),(4,t200662)])
theorem t184533_ok : checkTreeNode 12 85 13 [4,1,0,9,0,7,3,12,11,6,2] [] [] t184533 = true := by
  dsimp only [t184533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200660_ok,t200661_ok,t200662_ok]
  decide +kernel
def t184532 : CertTree := (.conflictDup 4 6 8 11)
theorem t184532_ok : checkTreeNode 12 85 13 [4,1,0,9,12,7,3,0,11,6,2] [] [] t184532 = true := by
  decide +kernel
def t184531 : CertTree := (.conflictDup 0 3 8 10)
theorem t184531_ok : checkTreeNode 12 85 13 [4,1,12,9,0,7,3,0,11,6,2] [] [] t184531 = true := by
  decide +kernel
def t184530 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184530_ok : checkTreeNode 12 85 13 [4,1,0,9,0,7,3,0,11,6,2] [12] [] t184530 = true := by
  decide +kernel
def t184529 : CertTree := (.branch false t200657 [(2,t200658),(4,t200659)])
theorem t184529_ok : checkTreeNode 12 85 13 [4,1,0,9,0,7,3,11,12,6,2] [] [] t184529 = true := by
  dsimp only [t184529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200657_ok,t200658_ok,t200659_ok]
  decide +kernel
def t184528 : CertTree := (.conflictDup 3 5 5 8)
theorem t184528_ok : checkTreeNode 12 85 13 [4,1,0,9,12,7,3,11,0,6,2] [] [] t184528 = true := by
  decide +kernel
def t184527 : CertTree := (.conflictDup 2 4 5 8)
theorem t184527_ok : checkTreeNode 12 85 13 [4,1,12,9,0,7,3,11,0,6,2] [] [] t184527 = true := by
  decide +kernel
def t184526 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184526_ok : checkTreeNode 12 85 13 [4,1,0,9,0,7,3,11,0,6,2] [12] [] t184526 = true := by
  decide +kernel
def t184525 : CertTree := (.conflictDup 3 5 8 11)
theorem t184525_ok : checkTreeNode 12 85 13 [4,1,0,9,11,7,3,0,12,6,2] [] [] t184525 = true := by
  decide +kernel
def t184524 : CertTree := (.branch false t200654 [(2,t200655),(8,t200656)])
theorem t184524_ok : checkTreeNode 12 85 13 [4,1,0,9,11,7,3,12,0,6,2] [] [] t184524 = true := by
  dsimp only [t184524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200654_ok,t200655_ok,t200656_ok]
  decide +kernel
def t184523 : CertTree := (.conflictDup 2 4 4 7)
theorem t184523_ok : checkTreeNode 12 85 13 [4,1,12,9,11,7,3,0,0,6,2] [] [] t184523 = true := by
  decide +kernel
def t184522 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184522_ok : checkTreeNode 12 85 13 [4,1,0,9,11,7,3,0,0,6,2] [12] [] t184522 = true := by
  decide +kernel
def t184521 : CertTree := (.advance 5 7 t200653)
theorem t184521_ok : checkTreeNode 12 85 13 [4,1,0,11,7,10,3,9,0,6,2] [] [] t184521 = true := by
  dsimp only [t184521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200653_ok]
  decide +kernel
def t184520 : CertTree := (.branch false t200650 [(2,t200651),(8,t200652)])
theorem t184520_ok : checkTreeNode 12 85 13 [4,1,0,10,7,11,3,9,0,6,2] [] [] t184520 = true := by
  dsimp only [t184520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200650_ok,t200651_ok,t200652_ok]
  decide +kernel
def t184519 : CertTree := (.advance 6 8 t200649)
theorem t184519_ok : checkTreeNode 12 85 13 [4,1,0,11,7,9,3,10,0,6,2] [] [] t184519 = true := by
  dsimp only [t184519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200649_ok]
  decide +kernel
def t184518 : CertTree := (.branch false t200646 [(2,t200647),(8,t200648)])
theorem t184518_ok : checkTreeNode 12 85 13 [4,1,0,10,7,9,3,11,0,6,2] [] [] t184518 = true := by
  dsimp only [t184518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200646_ok,t200647_ok,t200648_ok]
  decide +kernel
def t184517 : CertTree := (.conflictDup 4 6 8 10)
theorem t184517_ok : checkTreeNode 12 85 13 [4,1,0,9,7,11,3,10,12,6,2] [] [] t184517 = true := by
  decide +kernel
def t184516 : CertTree := (.conflictDup 1 3 6 8)
theorem t184516_ok : checkTreeNode 12 85 13 [4,1,12,9,7,11,3,10,0,6,2] [] [] t184516 = true := by
  decide +kernel
def t184515 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184515_ok : checkTreeNode 12 85 13 [4,1,0,9,7,11,3,10,0,6,2] [12] [] t184515 = true := by
  decide +kernel
def t184514 : CertTree := (.conflictDup 4 7 8 11)
theorem t184514_ok : checkTreeNode 12 85 13 [4,1,0,9,7,10,3,11,12,6,2] [] [] t184514 = true := by
  decide +kernel
def t184513 : CertTree := (.conflictDup 1 3 5 7)
theorem t184513_ok : checkTreeNode 12 85 13 [4,1,12,9,7,10,3,11,0,6,2] [] [] t184513 = true := by
  decide +kernel
def t184512 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184512_ok : checkTreeNode 12 85 13 [4,1,0,9,7,10,3,11,0,6,2] [12] [] t184512 = true := by
  decide +kernel
def t184511 : CertTree := (.conflictDup 1 4 8 11)
theorem t184511_ok : checkTreeNode 12 85 13 [4,1,10,9,7,0,3,0,12,6,2] [] [] t184511 = true := by
  decide +kernel
def t184510 : CertTree := (.conflictDup 0 3 6 8)
theorem t184510_ok : checkTreeNode 12 85 13 [4,1,10,9,7,0,3,12,0,6,2] [] [] t184510 = true := by
  decide +kernel
def t184509 : CertTree := (.conflictDup 0 3 5 7)
theorem t184509_ok : checkTreeNode 12 85 13 [4,1,10,9,7,12,3,0,0,6,2] [] [] t184509 = true := by
  decide +kernel
def t184508 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t184508_ok : checkTreeNode 12 85 13 [4,1,10,9,7,0,3,0,0,6,2] [12] [] t184508 = true := by
  decide +kernel
def t184507 : CertTree := (.branch false t200643 [(3,t200644),(5,t200645)])
theorem t184507_ok : checkTreeNode 12 85 13 [4,1,9,0,7,0,3,12,11,6,2] [] [] t184507 = true := by
  dsimp only [t184507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200643_ok,t200644_ok,t200645_ok]
  decide +kernel
def t184506 : CertTree := (.conflictDup 4 6 8 11)
theorem t184506_ok : checkTreeNode 12 85 13 [4,1,9,0,7,12,3,0,11,6,2] [] [] t184506 = true := by
  decide +kernel
def t184505 : CertTree := (.conflictDup 3 5 8 11)
theorem t184505_ok : checkTreeNode 12 85 13 [4,1,9,12,7,0,3,0,11,6,2] [] [] t184505 = true := by
  decide +kernel
def t184504 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t184504_ok : checkTreeNode 12 85 13 [4,1,9,0,7,0,3,0,11,6,2] [12] [] t184504 = true := by
  decide +kernel
def t184503 : CertTree := (.conflictDup 2 4 8 11)
theorem t184503_ok : checkTreeNode 12 85 13 [4,1,9,11,7,0,3,0,12,6,2] [] [] t184503 = true := by
  decide +kernel
def t184502 : CertTree := (.branch false t200640 [(5,t200641),(8,t200642)])
theorem t184502_ok : checkTreeNode 12 85 13 [4,1,9,11,7,0,3,12,0,6,2] [] [] t184502 = true := by
  dsimp only [t184502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200640_ok,t200641_ok,t200642_ok]
  decide +kernel
def t184501 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t184501_ok : checkTreeNode 12 85 13 [4,1,9,11,7,12,3,0,0,6,2] [] [] t184501 = true := by
  decide +kernel
def t184500 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t184500_ok : checkTreeNode 12 85 13 [4,1,9,11,7,0,3,0,0,6,2] [12] [] t184500 = true := by
  decide +kernel
def t155111 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155111_ok : checkTreeNode 12 85 12 [4,1,0,0,10,9,3,11,7,6,2] [] [] t155111 = true := by
  decide +kernel
def t155110 : CertTree := (.advance 5 7 t184573)
theorem t155110_ok : checkTreeNode 12 85 12 [4,1,0,11,10,9,3,0,7,6,2] [] [] t155110 = true := by
  dsimp only [t155110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184573_ok]
  decide +kernel
def t155109 : CertTree := (.conflictDup 1 3 5 7)
theorem t155109_ok : checkTreeNode 12 85 12 [4,1,11,0,10,9,3,0,7,6,2] [] [] t155109 = true := by
  decide +kernel
def t155108 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t155108_ok : checkTreeNode 12 85 12 [4,1,0,0,10,9,3,0,7,6,2] [11] [] t155108 = true := by
  decide +kernel
def t155107 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155107_ok : checkTreeNode 12 85 12 [4,1,0,10,0,9,3,11,7,6,2] [] [] t155107 = true := by
  decide +kernel
def t155106 : CertTree := (.advance 5 7 t184572)
theorem t155106_ok : checkTreeNode 12 85 12 [4,1,0,10,11,9,3,0,7,6,2] [] [] t155106 = true := by
  dsimp only [t155106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184572_ok]
  decide +kernel
def t155105 : CertTree := (.conflictDup 1 3 5 7)
theorem t155105_ok : checkTreeNode 12 85 12 [4,1,11,10,0,9,3,0,7,6,2] [] [] t155105 = true := by
  decide +kernel
def t155104 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155104_ok : checkTreeNode 12 85 12 [4,1,0,10,0,9,3,0,7,6,2] [11] [] t155104 = true := by
  decide +kernel
def t155103 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155103_ok : checkTreeNode 12 85 12 [4,1,0,10,9,0,3,11,7,6,2] [] [] t155103 = true := by
  decide +kernel
def t155102 : CertTree := (.branch false t184569 [(2,t184570),(7,t184571)])
theorem t155102_ok : checkTreeNode 12 85 12 [4,1,0,10,9,11,3,0,7,6,2] [] [] t155102 = true := by
  dsimp only [t155102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184569_ok,t184570_ok,t184571_ok]
  decide +kernel
def t155101 : CertTree := (.dual 10 [(1,p 0x1325071e398a),(2,p 0x1321071e318a)] [])
theorem t155101_ok : checkTreeNode 12 85 12 [4,1,11,10,9,0,3,0,7,6,2] [] [] t155101 = true := by
  decide +kernel
def t155100 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155100_ok : checkTreeNode 12 85 12 [4,1,0,10,9,0,3,0,7,6,2] [11] [] t155100 = true := by
  decide +kernel
def t155099 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155099_ok : checkTreeNode 12 85 12 [4,1,0,9,10,0,3,11,7,6,2] [] [] t155099 = true := by
  decide +kernel
def t155098 : CertTree := (.branch false t184566 [(2,t184567),(7,t184568)])
theorem t155098_ok : checkTreeNode 12 85 12 [4,1,0,9,10,11,3,0,7,6,2] [] [] t155098 = true := by
  dsimp only [t155098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184566_ok,t184567_ok,t184568_ok]
  decide +kernel
def t155097 : CertTree := (.dual 10000 [(3333,p 0x4c841c398c),(3334,p 0x318c)] [])
theorem t155097_ok : checkTreeNode 12 85 12 [4,1,11,9,10,0,3,0,7,6,2] [] [] t155097 = true := by
  decide +kernel
def t155096 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155096_ok : checkTreeNode 12 85 12 [4,1,0,9,10,0,3,0,7,6,2] [11] [] t155096 = true := by
  decide +kernel
def t155095 : CertTree := (.dual 10003 [(714,p 0x990628d2c418820c2),(715,p 0x88e628d2c418820c2)] [])
theorem t155095_ok : checkTreeNode 12 85 12 [4,1,0,0,9,0,3,7,11,6,2] [] [] t155095 = true := by
  decide +kernel
def t155094 : CertTree := (.branch false t184562 [(2,t184563),(3,t184564),(8,t184565)])
theorem t155094_ok : checkTreeNode 12 85 12 [4,1,0,0,9,11,3,7,0,6,2] [] [] t155094 = true := by
  dsimp only [t155094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184562_ok,t184563_ok,t184564_ok,t184565_ok]
  decide +kernel
def t155093 : CertTree := (.branch false t184558 [(2,t184559),(5,t184560),(8,t184561)])
theorem t155093_ok : checkTreeNode 12 85 12 [4,1,0,11,9,0,3,7,0,6,2] [] [] t155093 = true := by
  dsimp only [t155093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184558_ok,t184559_ok,t184560_ok,t184561_ok]
  decide +kernel
def t155092 : CertTree := (.dual 2 [(1,p 0x1294873182108),(1,p 0x94a42108)] [])
theorem t155092_ok : checkTreeNode 12 85 12 [4,1,11,0,9,0,3,7,0,6,2] [] [] t155092 = true := by
  decide +kernel
def t155091 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t155091_ok : checkTreeNode 12 85 12 [4,1,0,0,9,0,3,7,0,6,2] [11] [] t155091 = true := by
  decide +kernel
def t155090 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t155090_ok : checkTreeNode 12 85 12 [4,1,0,9,0,0,3,7,11,6,2] [] [] t155090 = true := by
  decide +kernel
def t155089 : CertTree := (.branch false t184554 [(2,t184555),(4,t184556),(8,t184557)])
theorem t155089_ok : checkTreeNode 12 85 12 [4,1,0,9,0,11,3,7,0,6,2] [] [] t155089 = true := by
  dsimp only [t155089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184554_ok,t184555_ok,t184556_ok,t184557_ok]
  decide +kernel
def t155088 : CertTree := (.branch false t184550 [(2,t184551),(5,t184552),(8,t184553)])
theorem t155088_ok : checkTreeNode 12 85 12 [4,1,0,9,11,0,3,7,0,6,2] [] [] t155088 = true := by
  dsimp only [t155088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184550_ok,t184551_ok,t184552_ok,t184553_ok]
  decide +kernel
def t155087 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t155087_ok : checkTreeNode 12 85 12 [4,1,11,9,0,0,3,7,0,6,2] [] [] t155087 = true := by
  decide +kernel
def t155086 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t155086_ok : checkTreeNode 12 85 12 [4,1,0,9,0,0,3,7,0,6,2] [11] [] t155086 = true := by
  decide +kernel
def t155085 : CertTree := (.dual 3 [(1,p 0x3c91c318818c2)] [])
theorem t155085_ok : checkTreeNode 12 85 12 [4,1,0,0,0,7,3,11,9,6,2] [] [] t155085 = true := by
  decide +kernel
def t155084 : CertTree := (.branch false t184546 [(2,t184547),(3,t184548),(7,t184549)])
theorem t155084_ok : checkTreeNode 12 85 12 [4,1,0,0,11,7,3,0,9,6,2] [] [] t155084 = true := by
  dsimp only [t155084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184546_ok,t184547_ok,t184548_ok,t184549_ok]
  decide +kernel
def t155083 : CertTree := (.branch false t184542 [(2,t184543),(4,t184544),(7,t184545)])
theorem t155083_ok : checkTreeNode 12 85 12 [4,1,0,11,0,7,3,0,9,6,2] [] [] t155083 = true := by
  dsimp only [t155083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184542_ok,t184543_ok,t184544_ok,t184545_ok]
  decide +kernel
def t155082 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t155082_ok : checkTreeNode 12 85 12 [4,1,11,0,0,7,3,0,9,6,2] [] [] t155082 = true := by
  decide +kernel
def t155081 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t155081_ok : checkTreeNode 12 85 12 [4,1,0,0,0,7,3,0,9,6,2] [11] [] t155081 = true := by
  decide +kernel
def t155080 : CertTree := (.conflictDup 4 7 8 11)
theorem t155080_ok : checkTreeNode 12 85 12 [4,1,0,0,9,7,3,0,11,6,2] [] [] t155080 = true := by
  decide +kernel
def t155079 : CertTree := (.branch false t184538 [(2,t184539),(3,t184540),(8,t184541)])
theorem t155079_ok : checkTreeNode 12 85 12 [4,1,0,0,9,7,3,11,0,6,2] [] [] t155079 = true := by
  dsimp only [t155079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184538_ok,t184539_ok,t184540_ok,t184541_ok]
  decide +kernel
def t155078 : CertTree := (.branch false t184534 [(2,t184535),(7,t184536),(8,t184537)])
theorem t155078_ok : checkTreeNode 12 85 12 [4,1,0,11,9,7,3,0,0,6,2] [] [] t155078 = true := by
  dsimp only [t155078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184534_ok,t184535_ok,t184536_ok,t184537_ok]
  decide +kernel
def t155077 : CertTree := (.conflictDup 0 3 4 6)
theorem t155077_ok : checkTreeNode 12 85 12 [4,1,11,0,9,7,3,0,0,6,2] [] [] t155077 = true := by
  decide +kernel
def t155076 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t155076_ok : checkTreeNode 12 85 12 [4,1,0,0,9,7,3,0,0,6,2] [11] [] t155076 = true := by
  decide +kernel
def t155075 : CertTree := (.branch false t184530 [(2,t184531),(4,t184532),(7,t184533)])
theorem t155075_ok : checkTreeNode 12 85 12 [4,1,0,9,0,7,3,0,11,6,2] [] [] t155075 = true := by
  dsimp only [t155075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184530_ok,t184531_ok,t184532_ok,t184533_ok]
  decide +kernel
def t155074 : CertTree := (.branch false t184526 [(2,t184527),(4,t184528),(8,t184529)])
theorem t155074_ok : checkTreeNode 12 85 12 [4,1,0,9,0,7,3,11,0,6,2] [] [] t155074 = true := by
  dsimp only [t155074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184526_ok,t184527_ok,t184528_ok,t184529_ok]
  decide +kernel
def t155073 : CertTree := (.branch false t184522 [(2,t184523),(7,t184524),(8,t184525)])
theorem t155073_ok : checkTreeNode 12 85 12 [4,1,0,9,11,7,3,0,0,6,2] [] [] t155073 = true := by
  dsimp only [t155073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184522_ok,t184523_ok,t184524_ok,t184525_ok]
  decide +kernel
def t155072 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t155072_ok : checkTreeNode 12 85 12 [4,1,11,9,0,7,3,0,0,6,2] [] [] t155072 = true := by
  decide +kernel
def t155071 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155071_ok : checkTreeNode 12 85 12 [4,1,0,9,0,7,3,0,0,6,2] [11] [] t155071 = true := by
  decide +kernel
def t155070 : CertTree := (.conflictDup 4 6 8 10)
theorem t155070_ok : checkTreeNode 12 85 12 [4,1,0,0,7,10,3,9,11,6,2] [] [] t155070 = true := by
  decide +kernel
def t155069 : CertTree := (.advance 6 8 t184521)
theorem t155069_ok : checkTreeNode 12 85 12 [4,1,0,11,7,10,3,9,0,6,2] [] [] t155069 = true := by
  dsimp only [t155069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184521_ok]
  decide +kernel
def t155068 : CertTree := (.conflictDup 1 3 6 8)
theorem t155068_ok : checkTreeNode 12 85 12 [4,1,11,0,7,10,3,9,0,6,2] [] [] t155068 = true := by
  decide +kernel
def t155067 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155067_ok : checkTreeNode 12 85 12 [4,1,0,0,7,10,3,9,0,6,2] [11] [] t155067 = true := by
  decide +kernel
def t155066 : CertTree := (.conflictDup 3 5 8 10)
theorem t155066_ok : checkTreeNode 12 85 12 [4,1,0,10,7,0,3,9,11,6,2] [] [] t155066 = true := by
  decide +kernel
def t155065 : CertTree := (.advance 6 8 t184520)
theorem t155065_ok : checkTreeNode 12 85 12 [4,1,0,10,7,11,3,9,0,6,2] [] [] t155065 = true := by
  dsimp only [t155065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184520_ok]
  decide +kernel
def t155064 : CertTree := (.conflictDup 1 3 6 8)
theorem t155064_ok : checkTreeNode 12 85 12 [4,1,11,10,7,0,3,9,0,6,2] [] [] t155064 = true := by
  decide +kernel
def t155063 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155063_ok : checkTreeNode 12 85 12 [4,1,0,10,7,0,3,9,0,6,2] [11] [] t155063 = true := by
  decide +kernel
def t155062 : CertTree := (.conflictDup 4 7 8 11)
theorem t155062_ok : checkTreeNode 12 85 12 [4,1,0,0,7,9,3,10,11,6,2] [] [] t155062 = true := by
  decide +kernel
def t155061 : CertTree := (.advance 5 7 t184519)
theorem t155061_ok : checkTreeNode 12 85 12 [4,1,0,11,7,9,3,10,0,6,2] [] [] t155061 = true := by
  dsimp only [t155061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184519_ok]
  decide +kernel
def t155060 : CertTree := (.conflictDup 1 3 5 7)
theorem t155060_ok : checkTreeNode 12 85 12 [4,1,11,0,7,9,3,10,0,6,2] [] [] t155060 = true := by
  decide +kernel
def t155059 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155059_ok : checkTreeNode 12 85 12 [4,1,0,0,7,9,3,10,0,6,2] [11] [] t155059 = true := by
  decide +kernel
def t155058 : CertTree := (.conflictDup 4 7 8 11)
theorem t155058_ok : checkTreeNode 12 85 12 [4,1,0,10,7,9,3,0,11,6,2] [] [] t155058 = true := by
  decide +kernel
def t155057 : CertTree := (.advance 5 7 t184518)
theorem t155057_ok : checkTreeNode 12 85 12 [4,1,0,10,7,9,3,11,0,6,2] [] [] t155057 = true := by
  dsimp only [t155057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184518_ok]
  decide +kernel
def t155056 : CertTree := (.conflictDup 1 3 5 7)
theorem t155056_ok : checkTreeNode 12 85 12 [4,1,11,10,7,9,3,0,0,6,2] [] [] t155056 = true := by
  decide +kernel
def t155055 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155055_ok : checkTreeNode 12 85 12 [4,1,0,10,7,9,3,0,0,6,2] [11] [] t155055 = true := by
  decide +kernel
def t155054 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155054_ok : checkTreeNode 12 85 12 [4,1,0,9,7,0,3,10,11,6,2] [] [] t155054 = true := by
  decide +kernel
def t155053 : CertTree := (.branch false t184515 [(2,t184516),(8,t184517)])
theorem t155053_ok : checkTreeNode 12 85 12 [4,1,0,9,7,11,3,10,0,6,2] [] [] t155053 = true := by
  dsimp only [t155053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184515_ok,t184516_ok,t184517_ok]
  decide +kernel
def t155052 : CertTree := (.conflictDup 0 3 3 5)
theorem t155052_ok : checkTreeNode 12 85 12 [4,1,11,9,7,0,3,10,0,6,2] [] [] t155052 = true := by
  decide +kernel
def t155051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t155051_ok : checkTreeNode 12 85 12 [4,1,0,9,7,0,3,10,0,6,2] [11] [] t155051 = true := by
  decide +kernel
def t155050 : CertTree := (.conflictDup 4 6 8 10)
theorem t155050_ok : checkTreeNode 12 85 12 [4,1,0,9,7,10,3,0,11,6,2] [] [] t155050 = true := by
  decide +kernel
def t155049 : CertTree := (.branch false t184512 [(2,t184513),(8,t184514)])
theorem t155049_ok : checkTreeNode 12 85 12 [4,1,0,9,7,10,3,11,0,6,2] [] [] t155049 = true := by
  dsimp only [t155049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184512_ok,t184513_ok,t184514_ok]
  decide +kernel
def t155048 : CertTree := (.conflictDup 2 4 4 7)
theorem t155048_ok : checkTreeNode 12 85 12 [4,1,11,9,7,10,3,0,0,6,2] [] [] t155048 = true := by
  decide +kernel
def t155047 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155047_ok : checkTreeNode 12 85 12 [4,1,0,9,7,10,3,0,0,6,2] [11] [] t155047 = true := by
  decide +kernel
def t155046 : CertTree := (.branch false t184508 [(5,t184509),(7,t184510),(8,t184511)])
theorem t155046_ok : checkTreeNode 12 85 12 [4,1,10,9,7,0,3,0,0,6,2] [] [] t155046 = true := by
  dsimp only [t155046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184508_ok,t184509_ok,t184510_ok,t184511_ok]
  decide +kernel
def t155045 : CertTree := (.branch false t184504 [(3,t184505),(5,t184506),(7,t184507)])
theorem t155045_ok : checkTreeNode 12 85 12 [4,1,9,0,7,0,3,0,11,6,2] [] [] t155045 = true := by
  dsimp only [t155045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184504_ok,t184505_ok,t184506_ok,t184507_ok]
  decide +kernel
def t155044 : CertTree := (.conflictDup 0 3 6 8)
theorem t155044_ok : checkTreeNode 12 85 12 [4,1,9,0,7,0,3,11,0,6,2] [] [] t155044 = true := by
  decide +kernel
def t155043 : CertTree := (.conflictDup 0 3 5 7)
theorem t155043_ok : checkTreeNode 12 85 12 [4,1,9,0,7,11,3,0,0,6,2] [] [] t155043 = true := by
  decide +kernel
def t155042 : CertTree := (.branch false t184500 [(5,t184501),(7,t184502),(8,t184503)])
theorem t155042_ok : checkTreeNode 12 85 12 [4,1,9,11,7,0,3,0,0,6,2] [] [] t155042 = true := by
  dsimp only [t155042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184500_ok,t184501_ok,t184502_ok,t184503_ok]
  decide +kernel
def t155041 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t155041_ok : checkTreeNode 12 85 12 [4,1,9,0,7,0,3,0,0,6,2] [11] [] t155041 = true := by
  decide +kernel
def t115061 : CertTree := (.conflictDup 6 8 8 10)
theorem t115061_ok : checkTreeNode 12 85 11 [4,1,0,0,0,9,3,10,7,6,2] [] [] t115061 = true := by
  decide +kernel
def t115060 : CertTree := (.branch false t155108 [(2,t155109),(3,t155110),(7,t155111)])
theorem t115060_ok : checkTreeNode 12 85 11 [4,1,0,0,10,9,3,0,7,6,2] [] [] t115060 = true := by
  dsimp only [t115060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155108_ok,t155109_ok,t155110_ok,t155111_ok]
  decide +kernel
def t115059 : CertTree := (.branch false t155104 [(2,t155105),(4,t155106),(7,t155107)])
theorem t115059_ok : checkTreeNode 12 85 11 [4,1,0,10,0,9,3,0,7,6,2] [] [] t115059 = true := by
  dsimp only [t115059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155104_ok,t155105_ok,t155106_ok,t155107_ok]
  decide +kernel
def t115058 : CertTree := (.conflictDup 0 3 8 11)
theorem t115058_ok : checkTreeNode 12 85 11 [4,1,10,0,0,9,3,0,7,6,2] [] [] t115058 = true := by
  decide +kernel
def t115057 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t115057_ok : checkTreeNode 12 85 11 [4,1,0,0,0,9,3,0,7,6,2] [10] [] t115057 = true := by
  decide +kernel
def t115056 : CertTree := (.conflictDup 6 8 8 10)
theorem t115056_ok : checkTreeNode 12 85 11 [4,1,0,0,9,0,3,10,7,6,2] [] [] t115056 = true := by
  decide +kernel
def t115055 : CertTree := (.conflictDup 5 7 8 10)
theorem t115055_ok : checkTreeNode 12 85 11 [4,1,0,0,9,10,3,0,7,6,2] [] [] t115055 = true := by
  decide +kernel
def t115054 : CertTree := (.branch false t155100 [(2,t155101),(5,t155102),(7,t155103)])
theorem t115054_ok : checkTreeNode 12 85 11 [4,1,0,10,9,0,3,0,7,6,2] [] [] t115054 = true := by
  dsimp only [t115054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155100_ok,t155101_ok,t155102_ok,t155103_ok]
  decide +kernel
def t115053 : CertTree := (.conflictDup 0 3 8 11)
theorem t115053_ok : checkTreeNode 12 85 11 [4,1,10,0,9,0,3,0,7,6,2] [] [] t115053 = true := by
  decide +kernel
def t115052 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t115052_ok : checkTreeNode 12 85 11 [4,1,0,0,9,0,3,0,7,6,2] [10] [] t115052 = true := by
  decide +kernel
def t115051 : CertTree := (.conflictDup 6 8 8 10)
theorem t115051_ok : checkTreeNode 12 85 11 [4,1,0,9,0,0,3,10,7,6,2] [] [] t115051 = true := by
  decide +kernel
def t115050 : CertTree := (.conflictDup 5 7 8 10)
theorem t115050_ok : checkTreeNode 12 85 11 [4,1,0,9,0,10,3,0,7,6,2] [] [] t115050 = true := by
  decide +kernel
def t115049 : CertTree := (.branch false t155096 [(2,t155097),(5,t155098),(7,t155099)])
theorem t115049_ok : checkTreeNode 12 85 11 [4,1,0,9,10,0,3,0,7,6,2] [] [] t115049 = true := by
  dsimp only [t115049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155096_ok,t155097_ok,t155098_ok,t155099_ok]
  decide +kernel
def t115048 : CertTree := (.conflictDup 0 3 8 11)
theorem t115048_ok : checkTreeNode 12 85 11 [4,1,10,9,0,0,3,0,7,6,2] [] [] t115048 = true := by
  decide +kernel
def t115047 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t115047_ok : checkTreeNode 12 85 11 [4,1,0,9,0,0,3,0,7,6,2] [10] [] t115047 = true := by
  decide +kernel
def t115046 : CertTree := (.branch false t155091 [(2,t155092),(3,t155093),(5,t155094),(8,t155095)])
theorem t115046_ok : checkTreeNode 12 85 11 [4,1,0,0,9,0,3,7,0,6,2] [] [] t115046 = true := by
  dsimp only [t115046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155091_ok,t155092_ok,t155093_ok,t155094_ok,t155095_ok]
  decide +kernel
def t115045 : CertTree := (.branch false t155086 [(2,t155087),(4,t155088),(5,t155089),(8,t155090)])
theorem t115045_ok : checkTreeNode 12 85 11 [4,1,0,9,0,0,3,7,0,6,2] [] [] t115045 = true := by
  dsimp only [t115045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155086_ok,t155087_ok,t155088_ok,t155089_ok,t155090_ok]
  decide +kernel
def t115044 : CertTree := (.branch false t155081 [(2,t155082),(3,t155083),(4,t155084),(7,t155085)])
theorem t115044_ok : checkTreeNode 12 85 11 [4,1,0,0,0,7,3,0,9,6,2] [] [] t115044 = true := by
  dsimp only [t115044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155081_ok,t155082_ok,t155083_ok,t155084_ok,t155085_ok]
  decide +kernel
def t115043 : CertTree := (.branch false t155076 [(2,t155077),(3,t155078),(7,t155079),(8,t155080)])
theorem t115043_ok : checkTreeNode 12 85 11 [4,1,0,0,9,7,3,0,0,6,2] [] [] t115043 = true := by
  dsimp only [t115043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155076_ok,t155077_ok,t155078_ok,t155079_ok,t155080_ok]
  decide +kernel
def t115042 : CertTree := (.branch false t155071 [(2,t155072),(4,t155073),(7,t155074),(8,t155075)])
theorem t115042_ok : checkTreeNode 12 85 11 [4,1,0,9,0,7,3,0,0,6,2] [] [] t115042 = true := by
  dsimp only [t115042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155071_ok,t155072_ok,t155073_ok,t155074_ok,t155075_ok]
  decide +kernel
def t115041 : CertTree := (.dual 10002 [(714,p 0x990628f2c518820c2),(715,p 0x88e628b24418820c2)] [])
theorem t115041_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,3,10,9,6,2] [] [] t115041 = true := by
  decide +kernel
def t115040 : CertTree := (.conflictDup 4 6 8 11)
theorem t115040_ok : checkTreeNode 12 85 11 [4,1,0,0,7,10,3,0,9,6,2] [] [] t115040 = true := by
  decide +kernel
def t115039 : CertTree := (.conflictDup 3 5 8 11)
theorem t115039_ok : checkTreeNode 12 85 11 [4,1,0,10,7,0,3,0,9,6,2] [] [] t115039 = true := by
  decide +kernel
def t115038 : CertTree := (.conflictDup 0 3 8 10)
theorem t115038_ok : checkTreeNode 12 85 11 [4,1,10,0,7,0,3,0,9,6,2] [] [] t115038 = true := by
  decide +kernel
def t115037 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t115037_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,3,0,9,6,2] [10] [] t115037 = true := by
  decide +kernel
def t115036 : CertTree := (.dual 10002 [(714,p 0x990628f2c518820c2),(715,p 0x88e628b24418820c2)] [])
theorem t115036_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,3,9,10,6,2] [] [] t115036 = true := by
  decide +kernel
def t115035 : CertTree := (.branch false t155067 [(2,t155068),(3,t155069),(8,t155070)])
theorem t115035_ok : checkTreeNode 12 85 11 [4,1,0,0,7,10,3,9,0,6,2] [] [] t115035 = true := by
  dsimp only [t115035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155067_ok,t155068_ok,t155069_ok,t155070_ok]
  decide +kernel
def t115034 : CertTree := (.branch false t155063 [(2,t155064),(5,t155065),(8,t155066)])
theorem t115034_ok : checkTreeNode 12 85 11 [4,1,0,10,7,0,3,9,0,6,2] [] [] t115034 = true := by
  dsimp only [t115034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155063_ok,t155064_ok,t155065_ok,t155066_ok]
  decide +kernel
def t115033 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t115033_ok : checkTreeNode 12 85 11 [4,1,10,0,7,0,3,9,0,6,2] [] [] t115033 = true := by
  decide +kernel
def t115032 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115032_ok : checkTreeNode 12 85 11 [4,1,0,0,7,0,3,9,0,6,2] [10] [] t115032 = true := by
  decide +kernel
def t115031 : CertTree := (.conflictDup 4 6 8 10)
theorem t115031_ok : checkTreeNode 12 85 11 [4,1,0,0,7,9,3,0,10,6,2] [] [] t115031 = true := by
  decide +kernel
def t115030 : CertTree := (.branch false t155059 [(2,t155060),(3,t155061),(8,t155062)])
theorem t115030_ok : checkTreeNode 12 85 11 [4,1,0,0,7,9,3,10,0,6,2] [] [] t115030 = true := by
  dsimp only [t115030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155059_ok,t155060_ok,t155061_ok,t155062_ok]
  decide +kernel
def t115029 : CertTree := (.branch false t155055 [(2,t155056),(7,t155057),(8,t155058)])
theorem t115029_ok : checkTreeNode 12 85 11 [4,1,0,10,7,9,3,0,0,6,2] [] [] t115029 = true := by
  dsimp only [t115029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155055_ok,t155056_ok,t155057_ok,t155058_ok]
  decide +kernel
def t115028 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t115028_ok : checkTreeNode 12 85 11 [4,1,10,0,7,9,3,0,0,6,2] [] [] t115028 = true := by
  decide +kernel
def t115027 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115027_ok : checkTreeNode 12 85 11 [4,1,0,0,7,9,3,0,0,6,2] [10] [] t115027 = true := by
  decide +kernel
def t115026 : CertTree := (.conflictDup 3 5 8 10)
theorem t115026_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,3,0,10,6,2] [] [] t115026 = true := by
  decide +kernel
def t115025 : CertTree := (.branch false t155051 [(2,t155052),(5,t155053),(8,t155054)])
theorem t115025_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,3,10,0,6,2] [] [] t115025 = true := by
  dsimp only [t115025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155051_ok,t155052_ok,t155053_ok,t155054_ok]
  decide +kernel
def t115024 : CertTree := (.branch false t155047 [(2,t155048),(7,t155049),(8,t155050)])
theorem t115024_ok : checkTreeNode 12 85 11 [4,1,0,9,7,10,3,0,0,6,2] [] [] t115024 = true := by
  dsimp only [t115024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155047_ok,t155048_ok,t155049_ok,t155050_ok]
  decide +kernel
def t115023 : CertTree := (.advance 1 3 t155046)
theorem t115023_ok : checkTreeNode 12 85 11 [4,1,10,9,7,0,3,0,0,6,2] [] [] t115023 = true := by
  dsimp only [t115023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155046_ok]
  decide +kernel
def t115022 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115022_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,3,0,0,6,2] [10] [] t115022 = true := by
  decide +kernel
def t115021 : CertTree := (.branch false t155041 [(3,t155042),(5,t155043),(7,t155044),(8,t155045)])
theorem t115021_ok : checkTreeNode 12 85 11 [4,1,9,0,7,0,3,0,0,6,2] [] [] t115021 = true := by
  dsimp only [t115021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155041_ok,t155042_ok,t155043_ok,t155044_ok,t155045_ok]
  decide +kernel
def t75836 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t75836_ok : checkTreeNode 12 85 10 [4,1,0,0,0,0,3,9,7,6,2] [] [] t75836 = true := by
  decide +kernel
def t75835 : CertTree := (.branch false t115057 [(2,t115058),(3,t115059),(4,t115060),(7,t115061)])
theorem t75835_ok : checkTreeNode 12 85 10 [4,1,0,0,0,9,3,0,7,6,2] [] [] t75835 = true := by
  dsimp only [t75835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115057_ok,t115058_ok,t115059_ok,t115060_ok,t115061_ok]
  decide +kernel
def t75834 : CertTree := (.branch false t115052 [(2,t115053),(3,t115054),(5,t115055),(7,t115056)])
theorem t75834_ok : checkTreeNode 12 85 10 [4,1,0,0,9,0,3,0,7,6,2] [] [] t75834 = true := by
  dsimp only [t75834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115052_ok,t115053_ok,t115054_ok,t115055_ok,t115056_ok]
  decide +kernel
def t75833 : CertTree := (.branch false t115047 [(2,t115048),(4,t115049),(5,t115050),(7,t115051)])
theorem t75833_ok : checkTreeNode 12 85 10 [4,1,0,9,0,0,3,0,7,6,2] [] [] t75833 = true := by
  dsimp only [t75833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115047_ok,t115048_ok,t115049_ok,t115050_ok,t115051_ok]
  decide +kernel
def t75832 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t75832_ok : checkTreeNode 12 85 10 [4,1,9,0,0,0,3,0,7,6,2] [] [] t75832 = true := by
  decide +kernel
def t75831 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t75831_ok : checkTreeNode 12 85 10 [4,1,0,0,0,0,3,0,7,6,2] [9] [] t75831 = true := by
  decide +kernel
def t75830 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t75830_ok : checkTreeNode 12 85 10 [4,1,0,0,0,0,3,7,9,6,2] [] [] t75830 = true := by
  decide +kernel
def t75829 : CertTree := (.dual 9998 [(714,p 0xb96940b49c4a4c44f24418820c2),(2857,p 0x25291648e18c4),(2143,p 0x162108)] [])
theorem t75829_ok : checkTreeNode 12 85 10 [4,1,0,0,0,9,3,7,0,6,2] [] [] t75829 = true := by
  decide +kernel
def t75828 : CertTree := (.advance 6 8 t115046)
theorem t75828_ok : checkTreeNode 12 85 10 [4,1,0,0,9,0,3,7,0,6,2] [] [] t75828 = true := by
  dsimp only [t75828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115046_ok]
  decide +kernel
def t75827 : CertTree := (.advance 6 8 t115045)
theorem t75827_ok : checkTreeNode 12 85 10 [4,1,0,9,0,0,3,7,0,6,2] [] [] t75827 = true := by
  dsimp only [t75827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115045_ok]
  decide +kernel
def t75826 : CertTree := (.conflictDup 1 3 6 8)
theorem t75826_ok : checkTreeNode 12 85 10 [4,1,9,0,0,0,3,7,0,6,2] [] [] t75826 = true := by
  decide +kernel
def t75825 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t75825_ok : checkTreeNode 12 85 10 [4,1,0,0,0,0,3,7,0,6,2] [9] [] t75825 = true := by
  decide +kernel
def t75824 : CertTree := (.advance 5 7 t115044)
theorem t75824_ok : checkTreeNode 12 85 10 [4,1,0,0,0,7,3,0,9,6,2] [] [] t75824 = true := by
  dsimp only [t75824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115044_ok]
  decide +kernel
def t75823 : CertTree := (.dual 9998 [(714,p 0xb96940b49c4a4c44f24418820c2),(2857,p 0x25291648e18c4),(2143,p 0x162108)] [])
theorem t75823_ok : checkTreeNode 12 85 10 [4,1,0,0,0,7,3,9,0,6,2] [] [] t75823 = true := by
  decide +kernel
def t75822 : CertTree := (.advance 5 7 t115043)
theorem t75822_ok : checkTreeNode 12 85 10 [4,1,0,0,9,7,3,0,0,6,2] [] [] t75822 = true := by
  dsimp only [t75822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115043_ok]
  decide +kernel
def t75821 : CertTree := (.advance 5 7 t115042)
theorem t75821_ok : checkTreeNode 12 85 10 [4,1,0,9,0,7,3,0,0,6,2] [] [] t75821 = true := by
  dsimp only [t75821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115042_ok]
  decide +kernel
def t75820 : CertTree := (.conflictDup 1 3 5 7)
theorem t75820_ok : checkTreeNode 12 85 10 [4,1,9,0,0,7,3,0,0,6,2] [] [] t75820 = true := by
  decide +kernel
def t75819 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t75819_ok : checkTreeNode 12 85 10 [4,1,0,0,0,7,3,0,0,6,2] [9] [] t75819 = true := by
  decide +kernel
def t75818 : CertTree := (.branch false t115037 [(2,t115038),(3,t115039),(5,t115040),(7,t115041)])
theorem t75818_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,3,0,9,6,2] [] [] t75818 = true := by
  dsimp only [t75818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115037_ok,t115038_ok,t115039_ok,t115040_ok,t115041_ok]
  decide +kernel
def t75817 : CertTree := (.branch false t115032 [(2,t115033),(3,t115034),(5,t115035),(8,t115036)])
theorem t75817_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,3,9,0,6,2] [] [] t75817 = true := by
  dsimp only [t75817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115032_ok,t115033_ok,t115034_ok,t115035_ok,t115036_ok]
  decide +kernel
def t75816 : CertTree := (.branch false t115027 [(2,t115028),(3,t115029),(7,t115030),(8,t115031)])
theorem t75816_ok : checkTreeNode 12 85 10 [4,1,0,0,7,9,3,0,0,6,2] [] [] t75816 = true := by
  dsimp only [t75816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115027_ok,t115028_ok,t115029_ok,t115030_ok,t115031_ok]
  decide +kernel
def t75815 : CertTree := (.branch false t115022 [(2,t115023),(5,t115024),(7,t115025),(8,t115026)])
theorem t75815_ok : checkTreeNode 12 85 10 [4,1,0,9,7,0,3,0,0,6,2] [] [] t75815 = true := by
  dsimp only [t75815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115022_ok,t115023_ok,t115024_ok,t115025_ok,t115026_ok]
  decide +kernel
def t75814 : CertTree := (.advance 1 3 t115021)
theorem t75814_ok : checkTreeNode 12 85 10 [4,1,9,0,7,0,3,0,0,6,2] [] [] t75814 = true := by
  dsimp only [t75814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115021_ok]
  decide +kernel
def t75813 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75813_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,3,0,0,6,2] [9] [] t75813 = true := by
  decide +kernel
def t40871 : CertTree := (.branch false t75831 [(2,t75832),(3,t75833),(4,t75834),(5,t75835),(7,t75836)])
theorem t40871_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,3,0,7,6,2] [] [] t40871 = true := by
  dsimp only [t40871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75831_ok,t75832_ok,t75833_ok,t75834_ok,t75835_ok,t75836_ok]
  decide +kernel
def t40870 : CertTree := (.branch false t75825 [(2,t75826),(3,t75827),(4,t75828),(5,t75829),(8,t75830)])
theorem t40870_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,3,7,0,6,2] [] [] t40870 = true := by
  dsimp only [t40870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75825_ok,t75826_ok,t75827_ok,t75828_ok,t75829_ok,t75830_ok]
  decide +kernel
def t40869 : CertTree := (.branch false t75819 [(2,t75820),(3,t75821),(4,t75822),(7,t75823),(8,t75824)])
theorem t40869_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,3,0,0,6,2] [] [] t40869 = true := by
  dsimp only [t40869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75819_ok,t75820_ok,t75821_ok,t75822_ok,t75823_ok,t75824_ok]
  decide +kernel
def t40868 : CertTree := (.branch false t75813 [(2,t75814),(3,t75815),(5,t75816),(7,t75817),(8,t75818)])
theorem t40868_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,3,0,0,6,2] [] [] t40868 = true := by
  dsimp only [t40868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75813_ok,t75814_ok,t75815_ok,t75816_ok,t75817_ok,t75818_ok]
  decide +kernel
def t20119 : CertTree := (.conflictDup 1 3 9 11)
theorem t20119_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,0,3,0,6,2] [] [] t20119 = true := by
  decide +kernel
def t20118 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t20118_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,0,3,0,6,2] [7] [] t20118 = true := by
  decide +kernel
def t20075 : CertTree := (.advance 9 11 t40871)
theorem t20075_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,3,0,7,6,2] [] [] t20075 = true := by
  dsimp only [t20075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40871_ok]
  decide +kernel
def t20074 : CertTree := (.advance 9 11 t40870)
theorem t20074_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,3,7,0,6,2] [] [] t20074 = true := by
  dsimp only [t20074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40870_ok]
  decide +kernel
def t20073 : CertTree := (.advance 9 11 t40869)
theorem t20073_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,3,0,0,6,2] [] [] t20073 = true := by
  dsimp only [t20073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40869_ok]
  decide +kernel
def t20072 : CertTree := (.advance 9 11 t40868)
theorem t20072_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,3,0,0,6,2] [] [] t20072 = true := by
  dsimp only [t20072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40868_ok]
  decide +kernel
end Pure12L85
