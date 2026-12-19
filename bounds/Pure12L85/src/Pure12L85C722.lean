import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210081 : CertTree := (.conflictDup 1 3 8 11)
theorem t210081_ok : checkTreeNode 12 85 16 [6,1,15,4,9,8,10,12,11,3,2] [] [] t210081 = true := by
  decide +kernel
def t210080 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210080_ok : checkTreeNode 12 85 16 [6,1,0,4,9,8,10,12,11,3,2] [15] [] t210080 = true := by
  decide +kernel
def t207636 : CertTree := (.branch false t210080 [(2,t210081)])
theorem t207636_ok : checkTreeNode 12 85 15 [6,1,0,4,9,8,10,12,11,3,2] [] [] t207636 = true := by
  dsimp only [t207636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210080_ok,t210081_ok]
  decide +kernel
def t200787 : CertTree := (.conflictDup 4 7 7 11)
theorem t200787_ok : checkTreeNode 12 85 14 [7,1,0,4,11,6,10,13,9,3,2] [] [] t200787 = true := by
  decide +kernel
def t200786 : CertTree := (.conflictDup 1 3 8 11)
theorem t200786_ok : checkTreeNode 12 85 14 [7,1,13,4,11,6,10,0,9,3,2] [] [] t200786 = true := by
  decide +kernel
def t200785 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200785_ok : checkTreeNode 12 85 14 [7,1,0,4,11,6,10,0,9,3,2] [13] [] t200785 = true := by
  decide +kernel
def t200784 : CertTree := (.conflictDup 3 6 7 10)
theorem t200784_ok : checkTreeNode 12 85 14 [6,1,0,4,11,10,8,13,9,3,2] [] [] t200784 = true := by
  decide +kernel
def t200783 : CertTree := (.conflictDup 1 3 8 11)
theorem t200783_ok : checkTreeNode 12 85 14 [6,1,13,4,11,10,8,0,9,3,2] [] [] t200783 = true := by
  decide +kernel
def t200782 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200782_ok : checkTreeNode 12 85 14 [6,1,0,4,11,10,8,0,9,3,2] [13] [] t200782 = true := by
  decide +kernel
def t200781 : CertTree := (.conflictDup 3 6 6 8)
theorem t200781_ok : checkTreeNode 12 85 14 [6,1,0,4,11,8,10,13,9,3,2] [] [] t200781 = true := by
  decide +kernel
def t200780 : CertTree := (.conflictDup 1 3 8 11)
theorem t200780_ok : checkTreeNode 12 85 14 [6,1,13,4,11,8,10,0,9,3,2] [] [] t200780 = true := by
  decide +kernel
def t200779 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200779_ok : checkTreeNode 12 85 14 [6,1,0,4,11,8,10,0,9,3,2] [13] [] t200779 = true := by
  decide +kernel
def t200778 : CertTree := (.conflictDup 2 4 8 11)
theorem t200778_ok : checkTreeNode 12 85 14 [6,1,13,4,10,8,11,9,12,3,2] [] [] t200778 = true := by
  decide +kernel
def t200777 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200777_ok : checkTreeNode 12 85 14 [6,1,0,4,10,8,11,9,12,3,2] [13] [] t200777 = true := by
  decide +kernel
def t200776 : CertTree := (.advance 8 10 t207636)
theorem t200776_ok : checkTreeNode 12 85 14 [6,1,0,4,9,8,10,12,11,3,2] [] [] t200776 = true := by
  dsimp only [t200776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207636_ok]
  decide +kernel
def t184805 : CertTree := (.branch false t200785 [(2,t200786),(7,t200787)])
theorem t184805_ok : checkTreeNode 12 85 13 [7,1,0,4,11,6,10,0,9,3,2] [] [] t184805 = true := by
  dsimp only [t184805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200785_ok,t200786_ok,t200787_ok]
  decide +kernel
def t184804 : CertTree := (.conflictDup 6 8 8 11)
theorem t184804_ok : checkTreeNode 12 85 13 [6,1,0,4,11,10,9,8,12,3,2] [] [] t184804 = true := by
  decide +kernel
def t184803 : CertTree := (.conflictDup 1 4 6 8)
theorem t184803_ok : checkTreeNode 12 85 13 [6,1,12,4,11,10,9,8,0,3,2] [] [] t184803 = true := by
  decide +kernel
def t184802 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184802_ok : checkTreeNode 12 85 13 [6,1,0,4,11,10,9,8,0,3,2] [12] [] t184802 = true := by
  decide +kernel
def t184801 : CertTree := (.conflictDup 3 5 8 10)
theorem t184801_ok : checkTreeNode 12 85 13 [6,1,0,4,11,9,10,8,12,3,2] [] [] t184801 = true := by
  decide +kernel
def t184800 : CertTree := (.conflictDup 2 5 5 8)
theorem t184800_ok : checkTreeNode 12 85 13 [6,1,12,4,11,9,10,8,0,3,2] [] [] t184800 = true := by
  decide +kernel
def t184799 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184799_ok : checkTreeNode 12 85 13 [6,1,0,4,11,9,10,8,0,3,2] [12] [] t184799 = true := by
  decide +kernel
def t184798 : CertTree := (.branch false t200782 [(2,t200783),(7,t200784)])
theorem t184798_ok : checkTreeNode 12 85 13 [6,1,0,4,11,10,8,0,9,3,2] [] [] t184798 = true := by
  dsimp only [t184798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200782_ok,t200783_ok,t200784_ok]
  decide +kernel
def t184797 : CertTree := (.conflictDup 6 8 8 11)
theorem t184797_ok : checkTreeNode 12 85 13 [6,1,0,4,11,10,8,9,12,3,2] [] [] t184797 = true := by
  decide +kernel
def t184796 : CertTree := (.conflictDup 1 4 6 8)
theorem t184796_ok : checkTreeNode 12 85 13 [6,1,12,4,11,10,8,9,0,3,2] [] [] t184796 = true := by
  decide +kernel
def t184795 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184795_ok : checkTreeNode 12 85 13 [6,1,0,4,11,10,8,9,0,3,2] [12] [] t184795 = true := by
  decide +kernel
def t184794 : CertTree := (.conflictDup 5 7 8 11)
theorem t184794_ok : checkTreeNode 12 85 13 [6,1,0,4,11,9,8,10,12,3,2] [] [] t184794 = true := by
  decide +kernel
def t184793 : CertTree := (.conflictDup 2 5 5 8)
theorem t184793_ok : checkTreeNode 12 85 13 [6,1,12,4,11,9,8,10,0,3,2] [] [] t184793 = true := by
  decide +kernel
def t184792 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184792_ok : checkTreeNode 12 85 13 [6,1,0,4,11,9,8,10,0,3,2] [12] [] t184792 = true := by
  decide +kernel
def t184791 : CertTree := (.conflictDup 3 6 7 9)
theorem t184791_ok : checkTreeNode 12 85 13 [6,1,0,4,9,10,8,12,11,3,2] [] [] t184791 = true := by
  decide +kernel
def t184790 : CertTree := (.conflictDup 2 4 8 11)
theorem t184790_ok : checkTreeNode 12 85 13 [6,1,12,4,9,10,8,0,11,3,2] [] [] t184790 = true := by
  decide +kernel
def t184789 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184789_ok : checkTreeNode 12 85 13 [6,1,0,4,9,10,8,0,11,3,2] [12] [] t184789 = true := by
  decide +kernel
def t184788 : CertTree := (.branch false t200779 [(2,t200780),(7,t200781)])
theorem t184788_ok : checkTreeNode 12 85 13 [6,1,0,4,11,8,10,0,9,3,2] [] [] t184788 = true := by
  dsimp only [t184788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200779_ok,t200780_ok,t200781_ok]
  decide +kernel
def t184787 : CertTree := (.conflictDup 3 5 8 11)
theorem t184787_ok : checkTreeNode 12 85 13 [6,1,0,4,12,8,10,9,11,3,2] [] [] t184787 = true := by
  decide +kernel
def t184786 : CertTree := (.conflictDup 2 4 8 11)
theorem t184786_ok : checkTreeNode 12 85 13 [6,1,12,4,0,8,10,9,11,3,2] [] [] t184786 = true := by
  decide +kernel
def t184785 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184785_ok : checkTreeNode 12 85 13 [6,1,0,4,0,8,10,9,11,3,2] [12] [] t184785 = true := by
  decide +kernel
def t184784 : CertTree := (.branch false t200777 [(2,t200778)])
theorem t184784_ok : checkTreeNode 12 85 13 [6,1,0,4,10,8,11,9,12,3,2] [] [] t184784 = true := by
  dsimp only [t184784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200777_ok,t200778_ok]
  decide +kernel
def t184783 : CertTree := (.conflictDup 0 3 5 7)
theorem t184783_ok : checkTreeNode 12 85 13 [6,1,12,4,10,8,11,9,0,3,2] [] [] t184783 = true := by
  decide +kernel
def t184782 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184782_ok : checkTreeNode 12 85 13 [6,1,0,4,10,8,11,9,0,3,2] [12] [] t184782 = true := by
  decide +kernel
def t184781 : CertTree := (.conflictDup 3 6 7 10)
theorem t184781_ok : checkTreeNode 12 85 13 [6,1,0,4,12,8,9,11,10,3,2] [] [] t184781 = true := by
  decide +kernel
def t184780 : CertTree := (.conflictDup 1 3 8 10)
theorem t184780_ok : checkTreeNode 12 85 13 [6,1,12,4,0,8,9,11,10,3,2] [] [] t184780 = true := by
  decide +kernel
def t184779 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184779_ok : checkTreeNode 12 85 13 [6,1,0,4,0,8,9,11,10,3,2] [12] [] t184779 = true := by
  decide +kernel
def t184778 : CertTree := (.conflictDup 3 5 8 11)
theorem t184778_ok : checkTreeNode 12 85 13 [6,1,0,4,12,8,9,10,11,3,2] [] [] t184778 = true := by
  decide +kernel
def t184777 : CertTree := (.conflictDup 2 4 8 11)
theorem t184777_ok : checkTreeNode 12 85 13 [6,1,12,4,0,8,9,10,11,3,2] [] [] t184777 = true := by
  decide +kernel
def t184776 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184776_ok : checkTreeNode 12 85 13 [6,1,0,4,0,8,9,10,11,3,2] [12] [] t184776 = true := by
  decide +kernel
def t184775 : CertTree := (.conflictDup 5 7 8 11)
theorem t184775_ok : checkTreeNode 12 85 13 [6,1,0,4,10,8,9,11,12,3,2] [] [] t184775 = true := by
  decide +kernel
def t184774 : CertTree := (.conflictDup 1 4 5 7)
theorem t184774_ok : checkTreeNode 12 85 13 [6,1,12,4,10,8,9,11,0,3,2] [] [] t184774 = true := by
  decide +kernel
def t184773 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184773_ok : checkTreeNode 12 85 13 [6,1,0,4,10,8,9,11,0,3,2] [12] [] t184773 = true := by
  decide +kernel
def t184772 : CertTree := (.advance 3 5 t200776)
theorem t184772_ok : checkTreeNode 12 85 13 [6,1,0,4,9,8,10,12,11,3,2] [] [] t184772 = true := by
  dsimp only [t184772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200776_ok]
  decide +kernel
def t184771 : CertTree := (.conflictDup 2 4 8 11)
theorem t184771_ok : checkTreeNode 12 85 13 [6,1,12,4,9,8,10,0,11,3,2] [] [] t184771 = true := by
  decide +kernel
def t184770 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184770_ok : checkTreeNode 12 85 13 [6,1,0,4,9,8,10,0,11,3,2] [12] [] t184770 = true := by
  decide +kernel
def t155456 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t155456_ok : checkTreeNode 12 85 12 [7,1,0,4,0,6,10,11,9,3,2] [] [] t155456 = true := by
  decide +kernel
def t155455 : CertTree := (.advance 8 10 t184805)
theorem t155455_ok : checkTreeNode 12 85 12 [7,1,0,4,11,6,10,0,9,3,2] [] [] t155455 = true := by
  dsimp only [t155455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184805_ok]
  decide +kernel
def t155454 : CertTree := (.conflictDup 1 3 8 10)
theorem t155454_ok : checkTreeNode 12 85 12 [7,1,11,4,0,6,10,0,9,3,2] [] [] t155454 = true := by
  decide +kernel
def t155453 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155453_ok : checkTreeNode 12 85 12 [7,1,0,4,0,6,10,0,9,3,2] [11] [] t155453 = true := by
  decide +kernel
def t155452 : CertTree := (.conflictDup 5 7 7 9)
theorem t155452_ok : checkTreeNode 12 85 12 [6,1,0,4,0,10,9,8,11,3,2] [] [] t155452 = true := by
  decide +kernel
def t155451 : CertTree := (.branch false t184802 [(2,t184803),(8,t184804)])
theorem t155451_ok : checkTreeNode 12 85 12 [6,1,0,4,11,10,9,8,0,3,2] [] [] t155451 = true := by
  dsimp only [t155451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184802_ok,t184803_ok,t184804_ok]
  decide +kernel
def t155450 : CertTree := (.dual 5 [(1,p 0x1729281a3148),(1,p 0x294a)] [])
theorem t155450_ok : checkTreeNode 12 85 12 [6,1,11,4,0,10,9,8,0,3,2] [] [] t155450 = true := by
  decide +kernel
def t155449 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155449_ok : checkTreeNode 12 85 12 [6,1,0,4,0,10,9,8,0,3,2] [11] [] t155449 = true := by
  decide +kernel
def t155448 : CertTree := (.conflictDup 5 7 7 9)
theorem t155448_ok : checkTreeNode 12 85 12 [6,1,0,4,0,9,10,8,11,3,2] [] [] t155448 = true := by
  decide +kernel
def t155447 : CertTree := (.branch false t184799 [(2,t184800),(8,t184801)])
theorem t155447_ok : checkTreeNode 12 85 12 [6,1,0,4,11,9,10,8,0,3,2] [] [] t155447 = true := by
  dsimp only [t155447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184799_ok,t184800_ok,t184801_ok]
  decide +kernel
def t155446 : CertTree := (.conflictDup 0 3 6 8)
theorem t155446_ok : checkTreeNode 12 85 12 [6,1,11,4,0,9,10,8,0,3,2] [] [] t155446 = true := by
  decide +kernel
def t155445 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155445_ok : checkTreeNode 12 85 12 [6,1,0,4,0,9,10,8,0,3,2] [11] [] t155445 = true := by
  decide +kernel
def t155444 : CertTree := (.conflictDup 3 5 8 10)
theorem t155444_ok : checkTreeNode 12 85 12 [6,1,0,4,10,9,0,8,11,3,2] [] [] t155444 = true := by
  decide +kernel
def t155443 : CertTree := (.conflictDup 4 6 6 8)
theorem t155443_ok : checkTreeNode 12 85 12 [6,1,0,4,10,9,11,8,0,3,2] [] [] t155443 = true := by
  decide +kernel
def t155442 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155442_ok : checkTreeNode 12 85 12 [6,1,11,4,10,9,0,8,0,3,2] [] [] t155442 = true := by
  decide +kernel
def t155441 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155441_ok : checkTreeNode 12 85 12 [6,1,0,4,10,9,0,8,0,3,2] [11] [] t155441 = true := by
  decide +kernel
def t155440 : CertTree := (.conflictDup 4 6 7 9)
theorem t155440_ok : checkTreeNode 12 85 12 [6,1,0,4,9,10,0,8,11,3,2] [] [] t155440 = true := by
  decide +kernel
def t155439 : CertTree := (.conflictDup 4 6 6 8)
theorem t155439_ok : checkTreeNode 12 85 12 [6,1,0,4,9,10,11,8,0,3,2] [] [] t155439 = true := by
  decide +kernel
def t155438 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155438_ok : checkTreeNode 12 85 12 [6,1,11,4,9,10,0,8,0,3,2] [] [] t155438 = true := by
  decide +kernel
def t155437 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155437_ok : checkTreeNode 12 85 12 [6,1,0,4,9,10,0,8,0,3,2] [11] [] t155437 = true := by
  decide +kernel
def t155436 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t155436_ok : checkTreeNode 12 85 12 [6,1,0,4,0,10,8,11,9,3,2] [] [] t155436 = true := by
  decide +kernel
def t155435 : CertTree := (.advance 8 10 t184798)
theorem t155435_ok : checkTreeNode 12 85 12 [6,1,0,4,11,10,8,0,9,3,2] [] [] t155435 = true := by
  dsimp only [t155435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184798_ok]
  decide +kernel
def t155434 : CertTree := (.conflictDup 1 3 8 10)
theorem t155434_ok : checkTreeNode 12 85 12 [6,1,11,4,0,10,8,0,9,3,2] [] [] t155434 = true := by
  decide +kernel
def t155433 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155433_ok : checkTreeNode 12 85 12 [6,1,0,4,0,10,8,0,9,3,2] [11] [] t155433 = true := by
  decide +kernel
def t155432 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t155432_ok : checkTreeNode 12 85 12 [6,1,0,4,0,10,8,9,11,3,2] [] [] t155432 = true := by
  decide +kernel
def t155431 : CertTree := (.branch false t184795 [(2,t184796),(8,t184797)])
theorem t155431_ok : checkTreeNode 12 85 12 [6,1,0,4,11,10,8,9,0,3,2] [] [] t155431 = true := by
  dsimp only [t155431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184795_ok,t184796_ok,t184797_ok]
  decide +kernel
def t155430 : CertTree := (.conflictDup 0 3 5 7)
theorem t155430_ok : checkTreeNode 12 85 12 [6,1,11,4,0,10,8,9,0,3,2] [] [] t155430 = true := by
  decide +kernel
def t155429 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155429_ok : checkTreeNode 12 85 12 [6,1,0,4,0,10,8,9,0,3,2] [11] [] t155429 = true := by
  decide +kernel
def t155428 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t155428_ok : checkTreeNode 12 85 12 [6,1,0,4,0,9,8,11,10,3,2] [] [] t155428 = true := by
  decide +kernel
def t155427 : CertTree := (.conflictDup 3 5 8 11)
theorem t155427_ok : checkTreeNode 12 85 12 [6,1,0,4,11,9,8,0,10,3,2] [] [] t155427 = true := by
  decide +kernel
def t155426 : CertTree := (.conflictDup 2 4 8 11)
theorem t155426_ok : checkTreeNode 12 85 12 [6,1,11,4,0,9,8,0,10,3,2] [] [] t155426 = true := by
  decide +kernel
def t155425 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155425_ok : checkTreeNode 12 85 12 [6,1,0,4,0,9,8,0,10,3,2] [11] [] t155425 = true := by
  decide +kernel
def t155424 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t155424_ok : checkTreeNode 12 85 12 [6,1,0,4,0,9,8,10,11,3,2] [] [] t155424 = true := by
  decide +kernel
def t155423 : CertTree := (.branch false t184792 [(2,t184793),(8,t184794)])
theorem t155423_ok : checkTreeNode 12 85 12 [6,1,0,4,11,9,8,10,0,3,2] [] [] t155423 = true := by
  dsimp only [t155423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184792_ok,t184793_ok,t184794_ok]
  decide +kernel
def t155422 : CertTree := (.conflictDup 0 3 6 8)
theorem t155422_ok : checkTreeNode 12 85 12 [6,1,11,4,0,9,8,10,0,3,2] [] [] t155422 = true := by
  decide +kernel
def t155421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155421_ok : checkTreeNode 12 85 12 [6,1,0,4,0,9,8,10,0,3,2] [11] [] t155421 = true := by
  decide +kernel
def t155420 : CertTree := (.conflictDup 3 5 8 10)
theorem t155420_ok : checkTreeNode 12 85 12 [6,1,0,4,10,9,8,0,11,3,2] [] [] t155420 = true := by
  decide +kernel
def t155419 : CertTree := (.conflictDup 4 6 6 8)
theorem t155419_ok : checkTreeNode 12 85 12 [6,1,0,4,10,9,8,11,0,3,2] [] [] t155419 = true := by
  decide +kernel
def t155418 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t155418_ok : checkTreeNode 12 85 12 [6,1,11,4,10,9,8,0,0,3,2] [] [] t155418 = true := by
  decide +kernel
def t155417 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155417_ok : checkTreeNode 12 85 12 [6,1,0,4,10,9,8,0,0,3,2] [11] [] t155417 = true := by
  decide +kernel
def t155416 : CertTree := (.branch false t184789 [(2,t184790),(7,t184791)])
theorem t155416_ok : checkTreeNode 12 85 12 [6,1,0,4,9,10,8,0,11,3,2] [] [] t155416 = true := by
  dsimp only [t155416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184789_ok,t184790_ok,t184791_ok]
  decide +kernel
def t155415 : CertTree := (.conflictDup 4 6 6 8)
theorem t155415_ok : checkTreeNode 12 85 12 [6,1,0,4,9,10,8,11,0,3,2] [] [] t155415 = true := by
  decide +kernel
def t155414 : CertTree := (.conflictDup 0 3 5 7)
theorem t155414_ok : checkTreeNode 12 85 12 [6,1,11,4,9,10,8,0,0,3,2] [] [] t155414 = true := by
  decide +kernel
def t155413 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155413_ok : checkTreeNode 12 85 12 [6,1,0,4,9,10,8,0,0,3,2] [11] [] t155413 = true := by
  decide +kernel
def t155412 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t155412_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,10,11,9,3,2] [] [] t155412 = true := by
  decide +kernel
def t155411 : CertTree := (.advance 8 10 t184788)
theorem t155411_ok : checkTreeNode 12 85 12 [6,1,0,4,11,8,10,0,9,3,2] [] [] t155411 = true := by
  dsimp only [t155411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184788_ok]
  decide +kernel
def t155410 : CertTree := (.conflictDup 1 3 8 10)
theorem t155410_ok : checkTreeNode 12 85 12 [6,1,11,4,0,8,10,0,9,3,2] [] [] t155410 = true := by
  decide +kernel
def t155409 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155409_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,10,0,9,3,2] [11] [] t155409 = true := by
  decide +kernel
def t155408 : CertTree := (.branch false t184785 [(2,t184786),(4,t184787)])
theorem t155408_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,10,9,11,3,2] [] [] t155408 = true := by
  dsimp only [t155408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184785_ok,t184786_ok,t184787_ok]
  decide +kernel
def t155407 : CertTree := (.conflictDup 4 6 6 8)
theorem t155407_ok : checkTreeNode 12 85 12 [6,1,0,4,11,8,10,9,0,3,2] [] [] t155407 = true := by
  decide +kernel
def t155406 : CertTree := (.conflictDup 0 3 5 7)
theorem t155406_ok : checkTreeNode 12 85 12 [6,1,11,4,0,8,10,9,0,3,2] [] [] t155406 = true := by
  decide +kernel
def t155405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155405_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,10,9,0,3,2] [11] [] t155405 = true := by
  decide +kernel
def t155404 : CertTree := (.conflictDup 3 5 8 10)
theorem t155404_ok : checkTreeNode 12 85 12 [6,1,0,4,10,8,0,9,11,3,2] [] [] t155404 = true := by
  decide +kernel
def t155403 : CertTree := (.branch false t184782 [(2,t184783),(8,t184784)])
theorem t155403_ok : checkTreeNode 12 85 12 [6,1,0,4,10,8,11,9,0,3,2] [] [] t155403 = true := by
  dsimp only [t155403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184782_ok,t184783_ok,t184784_ok]
  decide +kernel
def t155402 : CertTree := (.conflictDup 0 3 4 6)
theorem t155402_ok : checkTreeNode 12 85 12 [6,1,11,4,10,8,0,9,0,3,2] [] [] t155402 = true := by
  decide +kernel
def t155401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155401_ok : checkTreeNode 12 85 12 [6,1,0,4,10,8,0,9,0,3,2] [11] [] t155401 = true := by
  decide +kernel
def t155400 : CertTree := (.branch false t184779 [(2,t184780),(4,t184781)])
theorem t155400_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,9,11,10,3,2] [] [] t155400 = true := by
  dsimp only [t155400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184779_ok,t184780_ok,t184781_ok]
  decide +kernel
def t155399 : CertTree := (.conflictDup 3 5 8 11)
theorem t155399_ok : checkTreeNode 12 85 12 [6,1,0,4,11,8,9,0,10,3,2] [] [] t155399 = true := by
  decide +kernel
def t155398 : CertTree := (.conflictDup 2 4 8 11)
theorem t155398_ok : checkTreeNode 12 85 12 [6,1,11,4,0,8,9,0,10,3,2] [] [] t155398 = true := by
  decide +kernel
def t155397 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155397_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,9,0,10,3,2] [11] [] t155397 = true := by
  decide +kernel
def t155396 : CertTree := (.branch false t184776 [(2,t184777),(4,t184778)])
theorem t155396_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,9,10,11,3,2] [] [] t155396 = true := by
  dsimp only [t155396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184776_ok,t184777_ok,t184778_ok]
  decide +kernel
def t155395 : CertTree := (.conflictDup 4 6 6 8)
theorem t155395_ok : checkTreeNode 12 85 12 [6,1,0,4,11,8,9,10,0,3,2] [] [] t155395 = true := by
  decide +kernel
def t155394 : CertTree := (.dual 5 [(1,p 0x1729281a3148),(1,p 0x294a)] [])
theorem t155394_ok : checkTreeNode 12 85 12 [6,1,11,4,0,8,9,10,0,3,2] [] [] t155394 = true := by
  decide +kernel
def t155393 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155393_ok : checkTreeNode 12 85 12 [6,1,0,4,0,8,9,10,0,3,2] [11] [] t155393 = true := by
  decide +kernel
def t155392 : CertTree := (.conflictDup 3 5 8 10)
theorem t155392_ok : checkTreeNode 12 85 12 [6,1,0,4,10,8,9,0,11,3,2] [] [] t155392 = true := by
  decide +kernel
def t155391 : CertTree := (.branch false t184773 [(2,t184774),(8,t184775)])
theorem t155391_ok : checkTreeNode 12 85 12 [6,1,0,4,10,8,9,11,0,3,2] [] [] t155391 = true := by
  dsimp only [t155391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184773_ok,t184774_ok,t184775_ok]
  decide +kernel
def t155390 : CertTree := (.conflictDup 0 3 4 6)
theorem t155390_ok : checkTreeNode 12 85 12 [6,1,11,4,10,8,9,0,0,3,2] [] [] t155390 = true := by
  decide +kernel
def t155389 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155389_ok : checkTreeNode 12 85 12 [6,1,0,4,10,8,9,0,0,3,2] [11] [] t155389 = true := by
  decide +kernel
def t155388 : CertTree := (.conflictDup 3 6 7 9)
theorem t155388_ok : checkTreeNode 12 85 12 [6,1,0,4,9,8,0,10,11,3,2] [] [] t155388 = true := by
  decide +kernel
def t155387 : CertTree := (.conflictDup 3 6 6 8)
theorem t155387_ok : checkTreeNode 12 85 12 [6,1,0,4,9,8,11,10,0,3,2] [] [] t155387 = true := by
  decide +kernel
def t155386 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155386_ok : checkTreeNode 12 85 12 [6,1,11,4,9,8,0,10,0,3,2] [] [] t155386 = true := by
  decide +kernel
def t155385 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155385_ok : checkTreeNode 12 85 12 [6,1,0,4,9,8,0,10,0,3,2] [11] [] t155385 = true := by
  decide +kernel
def t155384 : CertTree := (.branch false t184770 [(2,t184771),(7,t184772)])
theorem t155384_ok : checkTreeNode 12 85 12 [6,1,0,4,9,8,10,0,11,3,2] [] [] t155384 = true := by
  dsimp only [t155384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184770_ok,t184771_ok,t184772_ok]
  decide +kernel
def t155383 : CertTree := (.conflictDup 3 6 6 8)
theorem t155383_ok : checkTreeNode 12 85 12 [6,1,0,4,9,8,10,11,0,3,2] [] [] t155383 = true := by
  decide +kernel
def t155382 : CertTree := (.conflictDup 0 3 5 7)
theorem t155382_ok : checkTreeNode 12 85 12 [6,1,11,4,9,8,10,0,0,3,2] [] [] t155382 = true := by
  decide +kernel
def t155381 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155381_ok : checkTreeNode 12 85 12 [6,1,0,4,9,8,10,0,0,3,2] [11] [] t155381 = true := by
  decide +kernel
def t115451 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t115451_ok : checkTreeNode 12 85 11 [7,1,0,4,0,6,0,10,9,3,2] [] [] t115451 = true := by
  decide +kernel
def t115450 : CertTree := (.branch false t155453 [(2,t155454),(4,t155455),(7,t155456)])
theorem t115450_ok : checkTreeNode 12 85 11 [7,1,0,4,0,6,10,0,9,3,2] [] [] t115450 = true := by
  dsimp only [t115450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155453_ok,t155454_ok,t155455_ok,t155456_ok]
  decide +kernel
def t115449 : CertTree := (.conflictDup 3 5 8 11)
theorem t115449_ok : checkTreeNode 12 85 11 [7,1,0,4,10,6,0,0,9,3,2] [] [] t115449 = true := by
  decide +kernel
def t115448 : CertTree := (.conflictDup 2 4 8 11)
theorem t115448_ok : checkTreeNode 12 85 11 [7,1,10,4,0,6,0,0,9,3,2] [] [] t115448 = true := by
  decide +kernel
def t115447 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t115447_ok : checkTreeNode 12 85 11 [7,1,0,4,0,6,0,0,9,3,2] [10] [] t115447 = true := by
  decide +kernel
def t115446 : CertTree := (.conflictDup 5 7 8 11)
theorem t115446_ok : checkTreeNode 12 85 11 [7,1,0,4,0,6,9,0,10,3,2] [] [] t115446 = true := by
  decide +kernel
def t115445 : CertTree := (.dual 10004 [(390,p 0x5cb4a05a4e2d2622414834618828c2),(129,p 0x172d281e39482c518820c2),(650,p 0x172d281e314824418820c2),(130,p 0x1729281e314824418820c2)] [])
theorem t115445_ok : checkTreeNode 12 85 11 [7,1,0,4,0,6,9,10,0,3,2] [] [] t115445 = true := by
  decide +kernel
def t115444 : CertTree := (.dual 10003 [(286,p 0x5d72d07168308414420834618828c2),(857,p 0x175c941c420c2c518820c2)] [])
theorem t115444_ok : checkTreeNode 12 85 11 [7,1,0,4,10,6,9,0,0,3,2] [] [] t115444 = true := by
  decide +kernel
def t115443 : CertTree := (.conflictDup 1 4 5 7)
theorem t115443_ok : checkTreeNode 12 85 11 [7,1,10,4,0,6,9,0,0,3,2] [] [] t115443 = true := by
  decide +kernel
def t115442 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115442_ok : checkTreeNode 12 85 11 [7,1,0,4,0,6,9,0,0,3,2] [10] [] t115442 = true := by
  decide +kernel
def t115441 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t115441_ok : checkTreeNode 12 85 11 [6,1,0,4,0,0,9,8,10,3,2] [] [] t115441 = true := by
  decide +kernel
def t115440 : CertTree := (.branch false t155449 [(2,t155450),(4,t155451),(8,t155452)])
theorem t115440_ok : checkTreeNode 12 85 11 [6,1,0,4,0,10,9,8,0,3,2] [] [] t115440 = true := by
  dsimp only [t115440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155449_ok,t155450_ok,t155451_ok,t155452_ok]
  decide +kernel
def t115439 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t115439_ok : checkTreeNode 12 85 11 [6,1,0,4,10,0,9,8,0,3,2] [] [] t115439 = true := by
  decide +kernel
def t115438 : CertTree := (.conflictDup 0 3 6 8)
theorem t115438_ok : checkTreeNode 12 85 11 [6,1,10,4,0,0,9,8,0,3,2] [] [] t115438 = true := by
  decide +kernel
def t115437 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115437_ok : checkTreeNode 12 85 11 [6,1,0,4,0,0,9,8,0,3,2] [10] [] t115437 = true := by
  decide +kernel
def t115436 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2)] [])
theorem t115436_ok : checkTreeNode 12 85 11 [6,1,0,4,0,9,0,8,10,3,2] [] [] t115436 = true := by
  decide +kernel
def t115435 : CertTree := (.branch false t155445 [(2,t155446),(4,t155447),(8,t155448)])
theorem t115435_ok : checkTreeNode 12 85 11 [6,1,0,4,0,9,10,8,0,3,2] [] [] t115435 = true := by
  dsimp only [t115435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155445_ok,t155446_ok,t155447_ok,t155448_ok]
  decide +kernel
def t115434 : CertTree := (.branch false t155441 [(2,t155442),(6,t155443),(8,t155444)])
theorem t115434_ok : checkTreeNode 12 85 11 [6,1,0,4,10,9,0,8,0,3,2] [] [] t115434 = true := by
  dsimp only [t115434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155441_ok,t155442_ok,t155443_ok,t155444_ok]
  decide +kernel
def t115433 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t115433_ok : checkTreeNode 12 85 11 [6,1,10,4,0,9,0,8,0,3,2] [] [] t115433 = true := by
  decide +kernel
def t115432 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115432_ok : checkTreeNode 12 85 11 [6,1,0,4,0,9,0,8,0,3,2] [10] [] t115432 = true := by
  decide +kernel
def t115431 : CertTree := (.conflictDup 3 5 8 10)
theorem t115431_ok : checkTreeNode 12 85 11 [6,1,0,4,9,0,0,8,10,3,2] [] [] t115431 = true := by
  decide +kernel
def t115430 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t115430_ok : checkTreeNode 12 85 11 [6,1,0,4,9,0,10,8,0,3,2] [] [] t115430 = true := by
  decide +kernel
def t115429 : CertTree := (.branch false t155437 [(2,t155438),(6,t155439),(8,t155440)])
theorem t115429_ok : checkTreeNode 12 85 11 [6,1,0,4,9,10,0,8,0,3,2] [] [] t115429 = true := by
  dsimp only [t115429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155437_ok,t155438_ok,t155439_ok,t155440_ok]
  decide +kernel
def t115428 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t115428_ok : checkTreeNode 12 85 11 [6,1,10,4,9,0,0,8,0,3,2] [] [] t115428 = true := by
  decide +kernel
def t115427 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115427_ok : checkTreeNode 12 85 11 [6,1,0,4,9,0,0,8,0,3,2] [10] [] t115427 = true := by
  decide +kernel
def t115426 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t115426_ok : checkTreeNode 12 85 11 [6,1,0,4,0,0,8,10,9,3,2] [] [] t115426 = true := by
  decide +kernel
def t115425 : CertTree := (.branch false t155433 [(2,t155434),(4,t155435),(7,t155436)])
theorem t115425_ok : checkTreeNode 12 85 11 [6,1,0,4,0,10,8,0,9,3,2] [] [] t115425 = true := by
  dsimp only [t115425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155433_ok,t155434_ok,t155435_ok,t155436_ok]
  decide +kernel
def t115424 : CertTree := (.conflictDup 3 5 8 11)
theorem t115424_ok : checkTreeNode 12 85 11 [6,1,0,4,10,0,8,0,9,3,2] [] [] t115424 = true := by
  decide +kernel
def t115423 : CertTree := (.conflictDup 2 4 8 11)
theorem t115423_ok : checkTreeNode 12 85 11 [6,1,10,4,0,0,8,0,9,3,2] [] [] t115423 = true := by
  decide +kernel
def t115422 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t115422_ok : checkTreeNode 12 85 11 [6,1,0,4,0,0,8,0,9,3,2] [10] [] t115422 = true := by
  decide +kernel
def t115421 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t115421_ok : checkTreeNode 12 85 11 [6,1,0,4,0,0,8,9,10,3,2] [] [] t115421 = true := by
  decide +kernel
def t115420 : CertTree := (.branch false t155429 [(2,t155430),(4,t155431),(8,t155432)])
theorem t115420_ok : checkTreeNode 12 85 11 [6,1,0,4,0,10,8,9,0,3,2] [] [] t115420 = true := by
  dsimp only [t115420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155429_ok,t155430_ok,t155431_ok,t155432_ok]
  decide +kernel
def t115419 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t115419_ok : checkTreeNode 12 85 11 [6,1,0,4,10,0,8,9,0,3,2] [] [] t115419 = true := by
  decide +kernel
def t115418 : CertTree := (.conflictDup 0 3 6 8)
theorem t115418_ok : checkTreeNode 12 85 11 [6,1,10,4,0,0,8,9,0,3,2] [] [] t115418 = true := by
  decide +kernel
def t115417 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115417_ok : checkTreeNode 12 85 11 [6,1,0,4,0,0,8,9,0,3,2] [10] [] t115417 = true := by
  decide +kernel
def t115416 : CertTree := (.branch false t155425 [(2,t155426),(4,t155427),(7,t155428)])
theorem t115416_ok : checkTreeNode 12 85 11 [6,1,0,4,0,9,8,0,10,3,2] [] [] t115416 = true := by
  dsimp only [t115416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155425_ok,t155426_ok,t155427_ok,t155428_ok]
  decide +kernel
def t115415 : CertTree := (.branch false t155421 [(2,t155422),(4,t155423),(8,t155424)])
theorem t115415_ok : checkTreeNode 12 85 11 [6,1,0,4,0,9,8,10,0,3,2] [] [] t115415 = true := by
  dsimp only [t115415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155421_ok,t155422_ok,t155423_ok,t155424_ok]
  decide +kernel
def t115414 : CertTree := (.branch false t155417 [(2,t155418),(7,t155419),(8,t155420)])
theorem t115414_ok : checkTreeNode 12 85 11 [6,1,0,4,10,9,8,0,0,3,2] [] [] t115414 = true := by
  dsimp only [t115414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155417_ok,t155418_ok,t155419_ok,t155420_ok]
  decide +kernel
def t115413 : CertTree := (.conflictDup 0 3 5 7)
theorem t115413_ok : checkTreeNode 12 85 11 [6,1,10,4,0,9,8,0,0,3,2] [] [] t115413 = true := by
  decide +kernel
def t115412 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115412_ok : checkTreeNode 12 85 11 [6,1,0,4,0,9,8,0,0,3,2] [10] [] t115412 = true := by
  decide +kernel
def t115411 : CertTree := (.conflictDup 3 5 8 10)
theorem t115411_ok : checkTreeNode 12 85 11 [6,1,0,4,9,0,8,0,10,3,2] [] [] t115411 = true := by
  decide +kernel
def t115410 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t115410_ok : checkTreeNode 12 85 11 [6,1,0,4,9,0,8,10,0,3,2] [] [] t115410 = true := by
  decide +kernel
def t115409 : CertTree := (.branch false t155413 [(2,t155414),(7,t155415),(8,t155416)])
theorem t115409_ok : checkTreeNode 12 85 11 [6,1,0,4,9,10,8,0,0,3,2] [] [] t115409 = true := by
  dsimp only [t115409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155413_ok,t155414_ok,t155415_ok,t155416_ok]
  decide +kernel
def t115408 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t115408_ok : checkTreeNode 12 85 11 [6,1,10,4,9,0,8,0,0,3,2] [] [] t115408 = true := by
  decide +kernel
def t115407 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115407_ok : checkTreeNode 12 85 11 [6,1,0,4,9,0,8,0,0,3,2] [10] [] t115407 = true := by
  decide +kernel
def t115406 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t115406_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,0,10,9,3,2] [] [] t115406 = true := by
  decide +kernel
def t115405 : CertTree := (.branch false t155409 [(2,t155410),(4,t155411),(7,t155412)])
theorem t115405_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,10,0,9,3,2] [] [] t115405 = true := by
  dsimp only [t115405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155409_ok,t155410_ok,t155411_ok,t155412_ok]
  decide +kernel
def t115404 : CertTree := (.conflictDup 3 5 8 11)
theorem t115404_ok : checkTreeNode 12 85 11 [6,1,0,4,10,8,0,0,9,3,2] [] [] t115404 = true := by
  decide +kernel
def t115403 : CertTree := (.conflictDup 2 4 8 11)
theorem t115403_ok : checkTreeNode 12 85 11 [6,1,10,4,0,8,0,0,9,3,2] [] [] t115403 = true := by
  decide +kernel
def t115402 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t115402_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,0,0,9,3,2] [10] [] t115402 = true := by
  decide +kernel
def t115401 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t115401_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,0,9,10,3,2] [] [] t115401 = true := by
  decide +kernel
def t115400 : CertTree := (.branch false t155405 [(2,t155406),(4,t155407),(8,t155408)])
theorem t115400_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,10,9,0,3,2] [] [] t115400 = true := by
  dsimp only [t115400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155405_ok,t155406_ok,t155407_ok,t155408_ok]
  decide +kernel
def t115399 : CertTree := (.branch false t155401 [(2,t155402),(6,t155403),(8,t155404)])
theorem t115399_ok : checkTreeNode 12 85 11 [6,1,0,4,10,8,0,9,0,3,2] [] [] t115399 = true := by
  dsimp only [t115399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155401_ok,t155402_ok,t155403_ok,t155404_ok]
  decide +kernel
def t115398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t115398_ok : checkTreeNode 12 85 11 [6,1,10,4,0,8,0,9,0,3,2] [] [] t115398 = true := by
  decide +kernel
def t115397 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115397_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,0,9,0,3,2] [10] [] t115397 = true := by
  decide +kernel
def t115396 : CertTree := (.branch false t155397 [(2,t155398),(4,t155399),(7,t155400)])
theorem t115396_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,9,0,10,3,2] [] [] t115396 = true := by
  dsimp only [t115396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155397_ok,t155398_ok,t155399_ok,t155400_ok]
  decide +kernel
def t115395 : CertTree := (.branch false t155393 [(2,t155394),(4,t155395),(8,t155396)])
theorem t115395_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,9,10,0,3,2] [] [] t115395 = true := by
  dsimp only [t115395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155393_ok,t155394_ok,t155395_ok,t155396_ok]
  decide +kernel
def t115394 : CertTree := (.branch false t155389 [(2,t155390),(7,t155391),(8,t155392)])
theorem t115394_ok : checkTreeNode 12 85 11 [6,1,0,4,10,8,9,0,0,3,2] [] [] t115394 = true := by
  dsimp only [t115394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155389_ok,t155390_ok,t155391_ok,t155392_ok]
  decide +kernel
def t115393 : CertTree := (.conflictDup 0 3 5 7)
theorem t115393_ok : checkTreeNode 12 85 11 [6,1,10,4,0,8,9,0,0,3,2] [] [] t115393 = true := by
  decide +kernel
def t115392 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115392_ok : checkTreeNode 12 85 11 [6,1,0,4,0,8,9,0,0,3,2] [10] [] t115392 = true := by
  decide +kernel
def t115391 : CertTree := (.conflictDup 3 5 8 10)
theorem t115391_ok : checkTreeNode 12 85 11 [6,1,0,4,9,8,0,0,10,3,2] [] [] t115391 = true := by
  decide +kernel
def t115390 : CertTree := (.branch false t155385 [(2,t155386),(6,t155387),(8,t155388)])
theorem t115390_ok : checkTreeNode 12 85 11 [6,1,0,4,9,8,0,10,0,3,2] [] [] t115390 = true := by
  dsimp only [t115390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155385_ok,t155386_ok,t155387_ok,t155388_ok]
  decide +kernel
def t115389 : CertTree := (.branch false t155381 [(2,t155382),(7,t155383),(8,t155384)])
theorem t115389_ok : checkTreeNode 12 85 11 [6,1,0,4,9,8,10,0,0,3,2] [] [] t115389 = true := by
  dsimp only [t115389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155381_ok,t155382_ok,t155383_ok,t155384_ok]
  decide +kernel
def t115388 : CertTree := (.conflictDup 0 3 4 6)
theorem t115388_ok : checkTreeNode 12 85 11 [6,1,10,4,9,8,0,0,0,3,2] [] [] t115388 = true := by
  decide +kernel
def t115387 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t115387_ok : checkTreeNode 12 85 11 [6,1,0,4,9,8,0,0,0,3,2] [10] [] t115387 = true := by
  decide +kernel
def t76235 : CertTree := (.branch false t115447 [(2,t115448),(4,t115449),(6,t115450),(7,t115451)])
theorem t76235_ok : checkTreeNode 12 85 10 [7,1,0,4,0,6,0,0,9,3,2] [] [] t76235 = true := by
  dsimp only [t76235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115447_ok,t115448_ok,t115449_ok,t115450_ok,t115451_ok]
  decide +kernel
def t76234 : CertTree := (.dual 4999 [(185,p 0xb9694172ce622414834618828c2),(93,p 0xb96941120e61e39482c518820c2),(370,p 0xb96941120e61e314824418820c2)] [])
theorem t76234_ok : checkTreeNode 12 85 10 [7,1,0,4,0,6,0,9,0,3,2] [] [] t76234 = true := by
  decide +kernel
def t76233 : CertTree := (.branch false t115442 [(2,t115443),(4,t115444),(7,t115445),(8,t115446)])
theorem t76233_ok : checkTreeNode 12 85 10 [7,1,0,4,0,6,9,0,0,3,2] [] [] t76233 = true := by
  dsimp only [t76233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115442_ok,t115443_ok,t115444_ok,t115445_ok,t115446_ok]
  decide +kernel
def t76232 : CertTree := (.dual 9995 [(169,p 0xbaeb94730839441c834618828c2),(1017,p 0xbae990730739439c82c518820c2),(339,p 0x2e89e39cc)] [])
theorem t76232_ok : checkTreeNode 12 85 10 [7,1,0,4,9,6,0,0,0,3,2] [] [] t76232 = true := by
  decide +kernel
def t76231 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t76231_ok : checkTreeNode 12 85 10 [7,1,9,4,0,6,0,0,0,3,2] [] [] t76231 = true := by
  decide +kernel
def t76230 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76230_ok : checkTreeNode 12 85 10 [7,1,0,4,0,6,0,0,0,3,2] [9] [] t76230 = true := by
  decide +kernel
def t76229 : CertTree := (.dual 10003 [(1429,p 0x2689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t76229_ok : checkTreeNode 12 85 10 [6,1,0,4,0,0,0,8,9,3,2] [] [] t76229 = true := by
  decide +kernel
def t76228 : CertTree := (.branch false t115437 [(2,t115438),(4,t115439),(5,t115440),(8,t115441)])
theorem t76228_ok : checkTreeNode 12 85 10 [6,1,0,4,0,0,9,8,0,3,2] [] [] t76228 = true := by
  dsimp only [t76228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115437_ok,t115438_ok,t115439_ok,t115440_ok,t115441_ok]
  decide +kernel
def t76227 : CertTree := (.branch false t115432 [(2,t115433),(4,t115434),(6,t115435),(8,t115436)])
theorem t76227_ok : checkTreeNode 12 85 10 [6,1,0,4,0,9,0,8,0,3,2] [] [] t76227 = true := by
  dsimp only [t76227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115432_ok,t115433_ok,t115434_ok,t115435_ok,t115436_ok]
  decide +kernel
def t76226 : CertTree := (.branch false t115427 [(2,t115428),(5,t115429),(6,t115430),(8,t115431)])
theorem t76226_ok : checkTreeNode 12 85 10 [6,1,0,4,9,0,0,8,0,3,2] [] [] t76226 = true := by
  dsimp only [t76226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115427_ok,t115428_ok,t115429_ok,t115430_ok,t115431_ok]
  decide +kernel
def t76225 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t76225_ok : checkTreeNode 12 85 10 [6,1,9,4,0,0,0,8,0,3,2] [] [] t76225 = true := by
  decide +kernel
def t76224 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t76224_ok : checkTreeNode 12 85 10 [6,1,0,4,0,0,0,8,0,3,2] [9] [] t76224 = true := by
  decide +kernel
def t76223 : CertTree := (.branch false t115422 [(2,t115423),(4,t115424),(5,t115425),(7,t115426)])
theorem t76223_ok : checkTreeNode 12 85 10 [6,1,0,4,0,0,8,0,9,3,2] [] [] t76223 = true := by
  dsimp only [t76223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115422_ok,t115423_ok,t115424_ok,t115425_ok,t115426_ok]
  decide +kernel
def t76222 : CertTree := (.branch false t115417 [(2,t115418),(4,t115419),(5,t115420),(8,t115421)])
theorem t76222_ok : checkTreeNode 12 85 10 [6,1,0,4,0,0,8,9,0,3,2] [] [] t76222 = true := by
  dsimp only [t76222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115417_ok,t115418_ok,t115419_ok,t115420_ok,t115421_ok]
  decide +kernel
def t76221 : CertTree := (.branch false t115412 [(2,t115413),(4,t115414),(7,t115415),(8,t115416)])
theorem t76221_ok : checkTreeNode 12 85 10 [6,1,0,4,0,9,8,0,0,3,2] [] [] t76221 = true := by
  dsimp only [t76221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115412_ok,t115413_ok,t115414_ok,t115415_ok,t115416_ok]
  decide +kernel
def t76220 : CertTree := (.branch false t115407 [(2,t115408),(5,t115409),(7,t115410),(8,t115411)])
theorem t76220_ok : checkTreeNode 12 85 10 [6,1,0,4,9,0,8,0,0,3,2] [] [] t76220 = true := by
  dsimp only [t76220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115407_ok,t115408_ok,t115409_ok,t115410_ok,t115411_ok]
  decide +kernel
def t76219 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t76219_ok : checkTreeNode 12 85 10 [6,1,9,4,0,0,8,0,0,3,2] [] [] t76219 = true := by
  decide +kernel
def t76218 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76218_ok : checkTreeNode 12 85 10 [6,1,0,4,0,0,8,0,0,3,2] [9] [] t76218 = true := by
  decide +kernel
def t76217 : CertTree := (.branch false t115402 [(2,t115403),(4,t115404),(6,t115405),(7,t115406)])
theorem t76217_ok : checkTreeNode 12 85 10 [6,1,0,4,0,8,0,0,9,3,2] [] [] t76217 = true := by
  dsimp only [t76217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115402_ok,t115403_ok,t115404_ok,t115405_ok,t115406_ok]
  decide +kernel
def t76216 : CertTree := (.branch false t115397 [(2,t115398),(4,t115399),(6,t115400),(8,t115401)])
theorem t76216_ok : checkTreeNode 12 85 10 [6,1,0,4,0,8,0,9,0,3,2] [] [] t76216 = true := by
  dsimp only [t76216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115397_ok,t115398_ok,t115399_ok,t115400_ok,t115401_ok]
  decide +kernel
def t76215 : CertTree := (.branch false t115392 [(2,t115393),(4,t115394),(7,t115395),(8,t115396)])
theorem t76215_ok : checkTreeNode 12 85 10 [6,1,0,4,0,8,9,0,0,3,2] [] [] t76215 = true := by
  dsimp only [t76215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115392_ok,t115393_ok,t115394_ok,t115395_ok,t115396_ok]
  decide +kernel
def t76214 : CertTree := (.branch false t115387 [(2,t115388),(6,t115389),(7,t115390),(8,t115391)])
theorem t76214_ok : checkTreeNode 12 85 10 [6,1,0,4,9,8,0,0,0,3,2] [] [] t76214 = true := by
  dsimp only [t76214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115387_ok,t115388_ok,t115389_ok,t115390_ok,t115391_ok]
  decide +kernel
def t76213 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t76213_ok : checkTreeNode 12 85 10 [6,1,9,4,0,8,0,0,0,3,2] [] [] t76213 = true := by
  decide +kernel
def t76212 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76212_ok : checkTreeNode 12 85 10 [6,1,0,4,0,8,0,0,0,3,2] [9] [] t76212 = true := by
  decide +kernel
def t41130 : CertTree := (.branch false t76230 [(2,t76231),(4,t76232),(6,t76233),(7,t76234),(8,t76235)])
theorem t41130_ok : checkTreeNode 12 85 9 [7,1,0,4,0,6,0,0,0,3,2] [] [] t41130 = true := by
  dsimp only [t41130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76230_ok,t76231_ok,t76232_ok,t76233_ok,t76234_ok,t76235_ok]
  decide +kernel
def t41129 : CertTree := (.dual 10002 [(1667,p 0xaa279a314824418820c2),(3333,p 0x2279a294a)] [])
theorem t41129_ok : checkTreeNode 12 85 9 [6,1,0,4,0,0,0,0,8,3,2] [] [] t41129 = true := by
  decide +kernel
def t41128 : CertTree := (.branch false t76224 [(2,t76225),(4,t76226),(5,t76227),(6,t76228),(8,t76229)])
theorem t41128_ok : checkTreeNode 12 85 9 [6,1,0,4,0,0,0,8,0,3,2] [] [] t41128 = true := by
  dsimp only [t41128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76224_ok,t76225_ok,t76226_ok,t76227_ok,t76228_ok,t76229_ok]
  decide +kernel
def t41127 : CertTree := (.branch false t76218 [(2,t76219),(4,t76220),(5,t76221),(7,t76222),(8,t76223)])
theorem t41127_ok : checkTreeNode 12 85 9 [6,1,0,4,0,0,8,0,0,3,2] [] [] t41127 = true := by
  dsimp only [t41127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76218_ok,t76219_ok,t76220_ok,t76221_ok,t76222_ok,t76223_ok]
  decide +kernel
def t41126 : CertTree := (.branch false t76212 [(2,t76213),(4,t76214),(6,t76215),(7,t76216),(8,t76217)])
theorem t41126_ok : checkTreeNode 12 85 9 [6,1,0,4,0,8,0,0,0,3,2] [] [] t41126 = true := by
  dsimp only [t41126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76212_ok,t76213_ok,t76214_ok,t76215_ok,t76216_ok,t76217_ok]
  decide +kernel
def t41125 : CertTree := (.dual 8 [(1,p 0x175d344731439882c518820c2),(1,p 0x2689e318c)] [])
theorem t41125_ok : checkTreeNode 12 85 9 [6,1,0,4,8,0,0,0,0,3,2] [] [] t41125 = true := by
  decide +kernel
def t41124 : CertTree := (.dual 48 [(2,p 0x175d74d11ca40c51852882942),(1,p 0x5d74d13c62902946),(2,p 0x2eba289e3148),(3,p 0x2e8a279a2948),(1,p 0x2279a294a)] [])
theorem t41124_ok : checkTreeNode 12 85 9 [6,1,8,4,0,0,0,0,0,3,2] [] [] t41124 = true := by
  decide +kernel
def t41123 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t41123_ok : checkTreeNode 12 85 9 [6,1,0,4,0,0,0,0,0,3,2] [8] [] t41123 = true := by
  decide +kernel
def t20202 : CertTree := (.dual 10004 [(146,p 0xbae59cc44829078e310d),(631,p 0xbaa41cc3c729058a3109),(485,p 0xba241cc3c62904883109),(49,p 0x3c739858a5205),(48,p 0x739c58a5205),(49,p 0xe7385),(4369,p 0x3)] [])
theorem t20202_ok : checkTreeNode 12 85 8 [0,1,0,4,0,6,0,0,7,3,2] [] [] t20202 = true := by
  decide +kernel
def t20201 : CertTree := (.dual 10003 [(455,p 0x172d282a41cc44629058a3109),(454,p 0x172d282641cc44629058a3109),(455,p 0x172d282641cc4462904883109),(454,p 0x5),(3637,p 0x3)] [])
theorem t20201_ok : checkTreeNode 12 85 8 [0,1,0,4,0,6,0,7,0,3,2] [] [] t20201 = true := by
  decide +kernel
def t20200 : CertTree := (.dual 10003 [(146,p 0x175cb41c5a0c44829078e310d),(631,p 0x175ca41c420c3c729058a3109),(485,p 0x175c841c420c3c62904883109),(97,p 0xa4a458a5205),(49,p 0x149485),(4369,p 0x3)] [])
theorem t20200_ok : checkTreeNode 12 85 8 [0,1,0,4,0,6,7,0,0,3,2] [] [] t20200 = true := by
  decide +kernel
def t20199 : CertTree := (.dual 10004 [(146,p 0x175d72ce610728839078e310d),(631,p 0x175d520e60e728739058a3109),(485,p 0xbae89073073944883109),(49,p 0xa4a478e7305),(97,p 0x29290e7385),(4369,p 0x3)] [])
theorem t20199_ok : checkTreeNode 12 85 8 [0,1,0,4,7,6,0,0,0,3,2] [] [] t20199 = true := by
  decide +kernel
def t20198 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a30a510b),(1,p 0xbae990730f18a40a5189),(2,p 0x5d744839878c5209),(3,p 0x5d144739868a5207),(1,p 0x111ce70a5285),(15,p 0x3)] [])
theorem t20198_ok : checkTreeNode 12 85 8 [0,1,7,4,0,6,0,0,0,3,2] [] [] t20198 = true := by
  decide +kernel
def t20197 : CertTree := (.advance 0 2 t41130)
theorem t20197_ok : checkTreeNode 12 85 8 [7,1,0,4,0,6,0,0,0,3,2] [] [] t20197 = true := by
  dsimp only [t20197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41130_ok]
  decide +kernel
def t20196 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44729068a310b),(1,p 0x2eba641cc3c62905883109),(2,p 0x2eba241cc3c62904883109),(3,p 0x2e8a239cc3452903863107),(1,p 0x111ce70a5285),(15,p 0x3)] [])
theorem t20196_ok : checkTreeNode 12 85 8 [0,1,0,4,0,6,0,0,0,3,2] [7] [] t20196 = true := by
  decide +kernel
def t20195 : CertTree := (.branch false t41123 [(2,t41124),(4,t41125),(5,t41126),(6,t41127),(7,t41128),(8,t41129)])
theorem t20195_ok : checkTreeNode 12 85 8 [6,1,0,4,0,0,0,0,0,3,2] [] [] t20195 = true := by
  dsimp only [t20195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41123_ok,t41124_ok,t41125_ok,t41126_ok,t41127_ok,t41128_ok,t41129_ok]
  decide +kernel
def t9175 : CertTree := (.branch false t20196 [(0,t20197),(2,t20198),(4,t20199),(6,t20200),(7,t20201),(8,t20202)])
theorem t9175_ok : checkTreeNode 12 85 7 [0,1,0,4,0,6,0,0,0,3,2] [] [] t9175 = true := by
  dsimp only [t9175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20196_ok,t20197_ok,t20198_ok,t20199_ok,t20200_ok,t20201_ok,t20202_ok]
  decide +kernel
def t9174 : CertTree := (.dual 9999 [(568,p 0x2ebae990628731068a310b),(227,p 0x2eba688e628731058a3109),(114,p 0x2eba278e628731058a3109),(227,p 0x2eba278e62863105883109),(228,p 0x2e89e68c6285),(227,p 0x2278c6305),(227,p 0x78c6305)] [])
theorem t9174_ok : checkTreeNode 12 85 7 [0,1,0,4,6,0,0,0,0,3,2] [] [] t9174 = true := by
  decide +kernel
def t9173 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394818a30a510b),(1,p 0x175d344f18a40a5189),(2,p 0xbae8a278c5209),(3,p 0xba289e68a5207),(1,p 0x89e68a5285),(15,p 0x3)] [])
theorem t9173_ok : checkTreeNode 12 85 7 [0,1,6,4,0,0,0,0,0,3,2] [] [] t9173 = true := by
  decide +kernel
def t9172 : CertTree := (.advance 0 2 t20195)
theorem t9172_ok : checkTreeNode 12 85 7 [6,1,0,4,0,0,0,0,0,3,2] [] [] t9172 = true := by
  dsimp only [t9172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20195_ok]
  decide +kernel
end Pure12L85
