import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208569 : CertTree := (.conflictDup 1 4 8 11)
theorem t208569_ok : checkTreeNode 12 85 16 [1,4,12,9,14,6,2,11,15,7,3] [] [] t208569 = true := by
  decide +kernel
def t208568 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208568_ok : checkTreeNode 12 85 16 [1,4,12,9,14,6,2,11,0,7,3] [15] [] t208568 = true := by
  decide +kernel
def t202641 : CertTree := (.conflictDup 3 5 8 10)
theorem t202641_ok : checkTreeNode 12 85 15 [1,4,0,9,12,6,2,11,14,7,3] [] [] t202641 = true := by
  decide +kernel
def t202640 : CertTree := (.conflictDup 0 3 5 8)
theorem t202640_ok : checkTreeNode 12 85 15 [1,4,14,9,12,6,2,11,0,7,3] [] [] t202640 = true := by
  decide +kernel
def t202639 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202639_ok : checkTreeNode 12 85 15 [1,4,0,9,12,6,2,11,0,7,3] [14] [] t202639 = true := by
  decide +kernel
def t202638 : CertTree := (.conflictDup 2 4 8 10)
theorem t202638_ok : checkTreeNode 12 85 15 [1,4,12,9,0,6,2,11,14,7,3] [] [] t202638 = true := by
  decide +kernel
def t202637 : CertTree := (.branch false t208568 [(8,t208569)])
theorem t202637_ok : checkTreeNode 12 85 15 [1,4,12,9,14,6,2,11,0,7,3] [] [] t202637 = true := by
  dsimp only [t202637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208568_ok,t208569_ok]
  decide +kernel
def t202636 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202636_ok : checkTreeNode 12 85 15 [1,4,12,9,0,6,2,11,0,7,3] [14] [] t202636 = true := by
  decide +kernel
def t189216 : CertTree := (.conflictDup 3 6 7 10)
theorem t189216_ok : checkTreeNode 12 85 14 [1,4,0,11,12,6,2,13,9,7,3] [] [] t189216 = true := by
  decide +kernel
def t189215 : CertTree := (.conflictDup 0 3 4 6)
theorem t189215_ok : checkTreeNode 12 85 14 [1,4,13,11,12,6,2,0,9,7,3] [] [] t189215 = true := by
  decide +kernel
def t189214 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189214_ok : checkTreeNode 12 85 14 [1,4,0,11,12,6,2,0,9,7,3] [13] [] t189214 = true := by
  decide +kernel
def t189213 : CertTree := (.conflictDup 4 6 6 8)
theorem t189213_ok : checkTreeNode 12 85 14 [1,4,0,11,9,6,2,13,12,7,3] [] [] t189213 = true := by
  decide +kernel
def t189212 : CertTree := (.conflictDup 1 3 4 7)
theorem t189212_ok : checkTreeNode 12 85 14 [1,4,13,11,9,6,2,0,12,7,3] [] [] t189212 = true := by
  decide +kernel
def t189211 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189211_ok : checkTreeNode 12 85 14 [1,4,0,11,9,6,2,0,12,7,3] [13] [] t189211 = true := by
  decide +kernel
def t189210 : CertTree := (.conflictDup 4 7 8 11)
theorem t189210_ok : checkTreeNode 12 85 14 [1,4,0,9,13,6,2,12,11,7,3] [] [] t189210 = true := by
  decide +kernel
def t189209 : CertTree := (.conflictDup 0 3 8 10)
theorem t189209_ok : checkTreeNode 12 85 14 [1,4,13,9,0,6,2,12,11,7,3] [] [] t189209 = true := by
  decide +kernel
def t189208 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189208_ok : checkTreeNode 12 85 14 [1,4,0,9,0,6,2,12,11,7,3] [13] [] t189208 = true := by
  decide +kernel
def t189207 : CertTree := (.branch false t202639 [(2,t202640),(8,t202641)])
theorem t189207_ok : checkTreeNode 12 85 14 [1,4,0,9,12,6,2,11,0,7,3] [] [] t189207 = true := by
  dsimp only [t189207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202639_ok,t202640_ok,t202641_ok]
  decide +kernel
def t189206 : CertTree := (.branch false t202636 [(4,t202637),(8,t202638)])
theorem t189206_ok : checkTreeNode 12 85 14 [1,4,12,9,0,6,2,11,0,7,3] [] [] t189206 = true := by
  dsimp only [t189206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202636_ok,t202637_ok,t202638_ok]
  decide +kernel
def t189205 : CertTree := (.conflictDup 0 4 7 9)
theorem t189205_ok : checkTreeNode 12 85 14 [1,4,11,9,0,6,2,13,12,7,3] [] [] t189205 = true := by
  decide +kernel
def t189204 : CertTree := (.conflictDup 3 5 8 11)
theorem t189204_ok : checkTreeNode 12 85 14 [1,4,11,9,13,6,2,0,12,7,3] [] [] t189204 = true := by
  decide +kernel
def t189203 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189203_ok : checkTreeNode 12 85 14 [1,4,11,9,0,6,2,0,12,7,3] [13] [] t189203 = true := by
  decide +kernel
def t189202 : CertTree := (.conflictDup 0 3 6 8)
theorem t189202_ok : checkTreeNode 12 85 14 [1,4,10,11,0,6,2,13,7,9,3] [] [] t189202 = true := by
  decide +kernel
def t189201 : CertTree := (.conflictDup 4 6 8 11)
theorem t189201_ok : checkTreeNode 12 85 14 [1,4,10,11,13,6,2,0,7,9,3] [] [] t189201 = true := by
  decide +kernel
def t189200 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189200_ok : checkTreeNode 12 85 14 [1,4,10,11,0,6,2,0,7,9,3] [13] [] t189200 = true := by
  decide +kernel
def t162702 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t162702_ok : checkTreeNode 12 85 13 [1,4,0,11,0,6,2,12,9,7,3] [] [] t162702 = true := by
  decide +kernel
def t162701 : CertTree := (.branch false t189214 [(2,t189215),(7,t189216)])
theorem t162701_ok : checkTreeNode 12 85 13 [1,4,0,11,12,6,2,0,9,7,3] [] [] t162701 = true := by
  dsimp only [t162701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189214_ok,t189215_ok,t189216_ok]
  decide +kernel
def t162700 : CertTree := (.conflictDup 1 3 8 10)
theorem t162700_ok : checkTreeNode 12 85 13 [1,4,12,11,0,6,2,0,9,7,3] [] [] t162700 = true := by
  decide +kernel
def t162699 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162699_ok : checkTreeNode 12 85 13 [1,4,0,11,0,6,2,0,9,7,3] [12] [] t162699 = true := by
  decide +kernel
def t162698 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x48e18c4)] [])
theorem t162698_ok : checkTreeNode 12 85 13 [1,4,0,0,9,6,2,12,11,7,3] [] [] t162698 = true := by
  decide +kernel
def t162697 : CertTree := (.conflictDup 3 5 8 11)
theorem t162697_ok : checkTreeNode 12 85 13 [1,4,0,12,9,6,2,0,11,7,3] [] [] t162697 = true := by
  decide +kernel
def t162696 : CertTree := (.conflictDup 0 3 4 7)
theorem t162696_ok : checkTreeNode 12 85 13 [1,4,12,0,9,6,2,0,11,7,3] [] [] t162696 = true := by
  decide +kernel
def t162695 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t162695_ok : checkTreeNode 12 85 13 [1,4,0,0,9,6,2,0,11,7,3] [12] [] t162695 = true := by
  decide +kernel
def t162694 : CertTree := (.branch false t189211 [(2,t189212),(7,t189213)])
theorem t162694_ok : checkTreeNode 12 85 13 [1,4,0,11,9,6,2,0,12,7,3] [] [] t162694 = true := by
  dsimp only [t162694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189211_ok,t189212_ok,t189213_ok]
  decide +kernel
def t162693 : CertTree := (.conflictDup 3 5 5 8)
theorem t162693_ok : checkTreeNode 12 85 13 [1,4,0,11,9,6,2,12,0,7,3] [] [] t162693 = true := by
  decide +kernel
def t162692 : CertTree := (.conflictDup 0 3 4 7)
theorem t162692_ok : checkTreeNode 12 85 13 [1,4,12,11,9,6,2,0,0,7,3] [] [] t162692 = true := by
  decide +kernel
def t162691 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162691_ok : checkTreeNode 12 85 13 [1,4,0,11,9,6,2,0,0,7,3] [12] [] t162691 = true := by
  decide +kernel
def t162690 : CertTree := (.branch false t189208 [(2,t189209),(4,t189210)])
theorem t162690_ok : checkTreeNode 12 85 13 [1,4,0,9,0,6,2,12,11,7,3] [] [] t162690 = true := by
  dsimp only [t162690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189208_ok,t189209_ok,t189210_ok]
  decide +kernel
def t162689 : CertTree := (.conflictDup 3 5 8 11)
theorem t162689_ok : checkTreeNode 12 85 13 [1,4,0,9,12,6,2,0,11,7,3] [] [] t162689 = true := by
  decide +kernel
def t162688 : CertTree := (.conflictDup 2 4 8 11)
theorem t162688_ok : checkTreeNode 12 85 13 [1,4,12,9,0,6,2,0,11,7,3] [] [] t162688 = true := by
  decide +kernel
def t162687 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162687_ok : checkTreeNode 12 85 13 [1,4,0,9,0,6,2,0,11,7,3] [12] [] t162687 = true := by
  decide +kernel
def t162686 : CertTree := (.conflictDup 5 8 8 10)
theorem t162686_ok : checkTreeNode 12 85 13 [1,4,0,9,0,6,2,11,12,7,3] [] [] t162686 = true := by
  decide +kernel
def t162685 : CertTree := (.advance 6 8 t189207)
theorem t162685_ok : checkTreeNode 12 85 13 [1,4,0,9,12,6,2,11,0,7,3] [] [] t162685 = true := by
  dsimp only [t162685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189207_ok]
  decide +kernel
def t162684 : CertTree := (.advance 6 8 t189206)
theorem t162684_ok : checkTreeNode 12 85 13 [1,4,12,9,0,6,2,11,0,7,3] [] [] t162684 = true := by
  dsimp only [t162684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189206_ok]
  decide +kernel
def t162683 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162683_ok : checkTreeNode 12 85 13 [1,4,0,9,0,6,2,11,0,7,3] [12] [] t162683 = true := by
  decide +kernel
def t162682 : CertTree := (.conflictDup 4 7 8 10)
theorem t162682_ok : checkTreeNode 12 85 13 [1,4,0,9,11,6,2,0,12,7,3] [] [] t162682 = true := by
  decide +kernel
def t162681 : CertTree := (.conflictDup 3 5 5 8)
theorem t162681_ok : checkTreeNode 12 85 13 [1,4,0,9,11,6,2,12,0,7,3] [] [] t162681 = true := by
  decide +kernel
def t162680 : CertTree := (.conflictDup 0 3 4 6)
theorem t162680_ok : checkTreeNode 12 85 13 [1,4,12,9,11,6,2,0,0,7,3] [] [] t162680 = true := by
  decide +kernel
def t162679 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162679_ok : checkTreeNode 12 85 13 [1,4,0,9,11,6,2,0,0,7,3] [12] [] t162679 = true := by
  decide +kernel
def t162678 : CertTree := (.branch false t189203 [(4,t189204),(7,t189205)])
theorem t162678_ok : checkTreeNode 12 85 13 [1,4,11,9,0,6,2,0,12,7,3] [] [] t162678 = true := by
  dsimp only [t162678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189203_ok,t189204_ok,t189205_ok]
  decide +kernel
def t162677 : CertTree := (.conflictDup 2 4 5 8)
theorem t162677_ok : checkTreeNode 12 85 13 [1,4,11,9,0,6,2,12,0,7,3] [] [] t162677 = true := by
  decide +kernel
def t162676 : CertTree := (.conflictDup 2 4 4 7)
theorem t162676_ok : checkTreeNode 12 85 13 [1,4,11,9,12,6,2,0,0,7,3] [] [] t162676 = true := by
  decide +kernel
def t162675 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162675_ok : checkTreeNode 12 85 13 [1,4,11,9,0,6,2,0,0,7,3] [12] [] t162675 = true := by
  decide +kernel
def t162674 : CertTree := (.branch false t189200 [(4,t189201),(7,t189202)])
theorem t162674_ok : checkTreeNode 12 85 13 [1,4,10,11,0,6,2,0,7,9,3] [] [] t162674 = true := by
  dsimp only [t162674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189200_ok,t189201_ok,t189202_ok]
  decide +kernel
def t162673 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t162673_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,2,9,12,10,3] [] [] t162673 = true := by
  decide +kernel
def t162672 : CertTree := (.dual 15 [(1,p 0x172d2816938b4984a4a3c718838c2)] [])
theorem t162672_ok : checkTreeNode 12 85 13 [1,4,0,7,12,6,2,9,0,10,3] [] [] t162672 = true := by
  decide +kernel
def t162671 : CertTree := (.conflictDup 0 3 5 8)
theorem t162671_ok : checkTreeNode 12 85 13 [1,4,12,7,0,6,2,9,0,10,3] [] [] t162671 = true := by
  decide +kernel
def t162670 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162670_ok : checkTreeNode 12 85 13 [1,4,0,7,0,6,2,9,0,10,3] [12] [] t162670 = true := by
  decide +kernel
def t124746 : CertTree := (.conflictDup 5 8 8 11)
theorem t124746_ok : checkTreeNode 12 85 12 [1,4,0,0,0,6,2,11,9,7,3] [] [] t124746 = true := by
  decide +kernel
def t124745 : CertTree := (.conflictDup 4 7 8 11)
theorem t124745_ok : checkTreeNode 12 85 12 [1,4,0,0,11,6,2,0,9,7,3] [] [] t124745 = true := by
  decide +kernel
def t124744 : CertTree := (.branch false t162699 [(2,t162700),(4,t162701),(7,t162702)])
theorem t124744_ok : checkTreeNode 12 85 12 [1,4,0,11,0,6,2,0,9,7,3] [] [] t124744 = true := by
  dsimp only [t124744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162699_ok,t162700_ok,t162701_ok,t162702_ok]
  decide +kernel
def t124743 : CertTree := (.conflictDup 0 3 8 10)
theorem t124743_ok : checkTreeNode 12 85 12 [1,4,11,0,0,6,2,0,9,7,3] [] [] t124743 = true := by
  decide +kernel
def t124742 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t124742_ok : checkTreeNode 12 85 12 [1,4,0,0,0,6,2,0,9,7,3] [11] [] t124742 = true := by
  decide +kernel
def t124741 : CertTree := (.branch false t162695 [(2,t162696),(3,t162697),(7,t162698)])
theorem t124741_ok : checkTreeNode 12 85 12 [1,4,0,0,9,6,2,0,11,7,3] [] [] t124741 = true := by
  dsimp only [t124741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162695_ok,t162696_ok,t162697_ok,t162698_ok]
  decide +kernel
def t124740 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t124740_ok : checkTreeNode 12 85 12 [1,4,0,0,9,6,2,11,0,7,3] [] [] t124740 = true := by
  decide +kernel
def t124739 : CertTree := (.branch false t162691 [(2,t162692),(7,t162693),(8,t162694)])
theorem t124739_ok : checkTreeNode 12 85 12 [1,4,0,11,9,6,2,0,0,7,3] [] [] t124739 = true := by
  dsimp only [t124739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162691_ok,t162692_ok,t162693_ok,t162694_ok]
  decide +kernel
def t124738 : CertTree := (.conflictDup 1 3 4 6)
theorem t124738_ok : checkTreeNode 12 85 12 [1,4,11,0,9,6,2,0,0,7,3] [] [] t124738 = true := by
  decide +kernel
def t124737 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t124737_ok : checkTreeNode 12 85 12 [1,4,0,0,9,6,2,0,0,7,3] [11] [] t124737 = true := by
  decide +kernel
def t124736 : CertTree := (.branch false t162687 [(2,t162688),(4,t162689),(7,t162690)])
theorem t124736_ok : checkTreeNode 12 85 12 [1,4,0,9,0,6,2,0,11,7,3] [] [] t124736 = true := by
  dsimp only [t124736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162687_ok,t162688_ok,t162689_ok,t162690_ok]
  decide +kernel
def t124735 : CertTree := (.branch false t162683 [(2,t162684),(4,t162685),(8,t162686)])
theorem t124735_ok : checkTreeNode 12 85 12 [1,4,0,9,0,6,2,11,0,7,3] [] [] t124735 = true := by
  dsimp only [t124735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162683_ok,t162684_ok,t162685_ok,t162686_ok]
  decide +kernel
def t124734 : CertTree := (.branch false t162679 [(2,t162680),(7,t162681),(8,t162682)])
theorem t124734_ok : checkTreeNode 12 85 12 [1,4,0,9,11,6,2,0,0,7,3] [] [] t124734 = true := by
  dsimp only [t124734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162679_ok,t162680_ok,t162681_ok,t162682_ok]
  decide +kernel
def t124733 : CertTree := (.branch false t162675 [(4,t162676),(7,t162677),(8,t162678)])
theorem t124733_ok : checkTreeNode 12 85 12 [1,4,11,9,0,6,2,0,0,7,3] [] [] t124733 = true := by
  dsimp only [t124733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162675_ok,t162676_ok,t162677_ok,t162678_ok]
  decide +kernel
def t124732 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124732_ok : checkTreeNode 12 85 12 [1,4,0,9,0,6,2,0,0,7,3] [11] [] t124732 = true := by
  decide +kernel
def t124731 : CertTree := (.conflictDup 5 8 8 11)
theorem t124731_ok : checkTreeNode 12 85 12 [1,4,0,10,0,6,2,11,7,9,3] [] [] t124731 = true := by
  decide +kernel
def t124730 : CertTree := (.conflictDup 4 7 8 11)
theorem t124730_ok : checkTreeNode 12 85 12 [1,4,0,10,11,6,2,0,7,9,3] [] [] t124730 = true := by
  decide +kernel
def t124729 : CertTree := (.conflictDup 0 3 8 10)
theorem t124729_ok : checkTreeNode 12 85 12 [1,4,11,10,0,6,2,0,7,9,3] [] [] t124729 = true := by
  decide +kernel
def t124728 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124728_ok : checkTreeNode 12 85 12 [1,4,0,10,0,6,2,0,7,9,3] [11] [] t124728 = true := by
  decide +kernel
def t124727 : CertTree := (.conflictDup 5 8 8 11)
theorem t124727_ok : checkTreeNode 12 85 12 [1,4,10,0,0,6,2,11,7,9,3] [] [] t124727 = true := by
  decide +kernel
def t124726 : CertTree := (.conflictDup 4 7 8 11)
theorem t124726_ok : checkTreeNode 12 85 12 [1,4,10,0,11,6,2,0,7,9,3] [] [] t124726 = true := by
  decide +kernel
def t124725 : CertTree := (.advance 9 11 t162674)
theorem t124725_ok : checkTreeNode 12 85 12 [1,4,10,11,0,6,2,0,7,9,3] [] [] t124725 = true := by
  dsimp only [t124725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162674_ok]
  decide +kernel
def t124724 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t124724_ok : checkTreeNode 12 85 12 [1,4,10,0,0,6,2,0,7,9,3] [11] [] t124724 = true := by
  decide +kernel
def t124723 : CertTree := (.conflictDup 6 8 9 11)
theorem t124723_ok : checkTreeNode 12 85 12 [1,4,0,9,0,6,2,11,7,10,3] [] [] t124723 = true := by
  decide +kernel
def t124722 : CertTree := (.conflictDup 3 5 8 11)
theorem t124722_ok : checkTreeNode 12 85 12 [1,4,0,9,11,6,2,0,7,10,3] [] [] t124722 = true := by
  decide +kernel
def t124721 : CertTree := (.conflictDup 2 4 8 11)
theorem t124721_ok : checkTreeNode 12 85 12 [1,4,11,9,0,6,2,0,7,10,3] [] [] t124721 = true := by
  decide +kernel
def t124720 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124720_ok : checkTreeNode 12 85 12 [1,4,0,9,0,6,2,0,7,10,3] [11] [] t124720 = true := by
  decide +kernel
def t124719 : CertTree := (.conflictDup 0 3 9 11)
theorem t124719_ok : checkTreeNode 12 85 12 [1,4,9,0,10,6,2,0,7,11,3] [] [] t124719 = true := by
  decide +kernel
def t124718 : CertTree := (.conflictDup 4 7 7 9)
theorem t124718_ok : checkTreeNode 12 85 12 [1,4,9,0,10,6,2,11,7,0,3] [] [] t124718 = true := by
  decide +kernel
def t124717 : CertTree := (.dual 11 [(1,p 0x5cb524b968389418420a)] [])
theorem t124717_ok : checkTreeNode 12 85 12 [1,4,9,11,10,6,2,0,7,0,3] [] [] t124717 = true := by
  decide +kernel
def t124716 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t124716_ok : checkTreeNode 12 85 12 [1,4,9,0,10,6,2,0,7,0,3] [11] [] t124716 = true := by
  decide +kernel
def t124715 : CertTree := (.conflictDup 5 8 8 10)
theorem t124715_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,2,11,10,9,3] [] [] t124715 = true := by
  decide +kernel
def t124714 : CertTree := (.conflictDup 4 7 8 10)
theorem t124714_ok : checkTreeNode 12 85 12 [1,4,0,7,11,6,2,0,10,9,3] [] [] t124714 = true := by
  decide +kernel
def t124713 : CertTree := (.conflictDup 1 4 8 11)
theorem t124713_ok : checkTreeNode 12 85 12 [1,4,11,7,0,6,2,0,10,9,3] [] [] t124713 = true := by
  decide +kernel
def t124712 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124712_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,2,0,10,9,3] [11] [] t124712 = true := by
  decide +kernel
def t124711 : CertTree := (.conflictDup 6 8 9 11)
theorem t124711_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,2,11,9,10,3] [] [] t124711 = true := by
  decide +kernel
def t124710 : CertTree := (.conflictDup 4 7 8 10)
theorem t124710_ok : checkTreeNode 12 85 12 [1,4,0,7,11,6,2,0,9,10,3] [] [] t124710 = true := by
  decide +kernel
def t124709 : CertTree := (.conflictDup 1 4 8 11)
theorem t124709_ok : checkTreeNode 12 85 12 [1,4,11,7,0,6,2,0,9,10,3] [] [] t124709 = true := by
  decide +kernel
def t124708 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124708_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,2,0,9,10,3] [11] [] t124708 = true := by
  decide +kernel
def t124707 : CertTree := (.branch false t162670 [(2,t162671),(4,t162672),(8,t162673)])
theorem t124707_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,2,9,0,10,3] [] [] t124707 = true := by
  dsimp only [t124707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162670_ok,t162671_ok,t162672_ok,t162673_ok]
  decide +kernel
def t87823 : CertTree := (.branch false t124742 [(2,t124743),(3,t124744),(4,t124745),(7,t124746)])
theorem t87823_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,2,0,9,7,3] [] [] t87823 = true := by
  dsimp only [t87823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124742_ok,t124743_ok,t124744_ok,t124745_ok,t124746_ok]
  decide +kernel
def t87822 : CertTree := (.branch false t124737 [(2,t124738),(3,t124739),(7,t124740),(8,t124741)])
theorem t87822_ok : checkTreeNode 12 85 11 [1,4,0,0,9,6,2,0,0,7,3] [] [] t87822 = true := by
  dsimp only [t87822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124737_ok,t124738_ok,t124739_ok,t124740_ok,t124741_ok]
  decide +kernel
def t87821 : CertTree := (.branch false t124732 [(2,t124733),(4,t124734),(7,t124735),(8,t124736)])
theorem t87821_ok : checkTreeNode 12 85 11 [1,4,0,9,0,6,2,0,0,7,3] [] [] t87821 = true := by
  dsimp only [t87821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124732_ok,t124733_ok,t124734_ok,t124735_ok,t124736_ok]
  decide +kernel
def t87820 : CertTree := (.conflictDup 6 8 9 11)
theorem t87820_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,2,10,7,9,3] [] [] t87820 = true := by
  decide +kernel
def t87819 : CertTree := (.conflictDup 4 6 8 10)
theorem t87819_ok : checkTreeNode 12 85 11 [1,4,0,0,10,6,2,0,7,9,3] [] [] t87819 = true := by
  decide +kernel
def t87818 : CertTree := (.branch false t124728 [(2,t124729),(4,t124730),(7,t124731)])
theorem t87818_ok : checkTreeNode 12 85 11 [1,4,0,10,0,6,2,0,7,9,3] [] [] t87818 = true := by
  dsimp only [t87818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124728_ok,t124729_ok,t124730_ok,t124731_ok]
  decide +kernel
def t87817 : CertTree := (.branch false t124724 [(3,t124725),(4,t124726),(7,t124727)])
theorem t87817_ok : checkTreeNode 12 85 11 [1,4,10,0,0,6,2,0,7,9,3] [] [] t87817 = true := by
  dsimp only [t87817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124724_ok,t124725_ok,t124726_ok,t124727_ok]
  decide +kernel
def t87816 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87816_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,2,0,7,9,3] [10] [] t87816 = true := by
  decide +kernel
def t87815 : CertTree := (.conflictDup 4 7 8 10)
theorem t87815_ok : checkTreeNode 12 85 11 [1,4,0,0,9,6,2,0,7,10,3] [] [] t87815 = true := by
  decide +kernel
def t87814 : CertTree := (.conflictDup 4 7 7 9)
theorem t87814_ok : checkTreeNode 12 85 11 [1,4,0,0,9,6,2,10,7,0,3] [] [] t87814 = true := by
  decide +kernel
def t87813 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87813_ok : checkTreeNode 12 85 11 [1,4,0,10,9,6,2,0,7,0,3] [] [] t87813 = true := by
  decide +kernel
def t87812 : CertTree := (.conflictDup 0 3 4 6)
theorem t87812_ok : checkTreeNode 12 85 11 [1,4,10,0,9,6,2,0,7,0,3] [] [] t87812 = true := by
  decide +kernel
def t87811 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t87811_ok : checkTreeNode 12 85 11 [1,4,0,0,9,6,2,0,7,0,3] [10] [] t87811 = true := by
  decide +kernel
def t87810 : CertTree := (.branch false t124720 [(2,t124721),(4,t124722),(7,t124723)])
theorem t87810_ok : checkTreeNode 12 85 11 [1,4,0,9,0,6,2,0,7,10,3] [] [] t87810 = true := by
  dsimp only [t87810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124720_ok,t124721_ok,t124722_ok,t124723_ok]
  decide +kernel
def t87809 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t87809_ok : checkTreeNode 12 85 11 [1,4,0,9,0,6,2,10,7,0,3] [] [] t87809 = true := by
  decide +kernel
def t87808 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87808_ok : checkTreeNode 12 85 11 [1,4,0,9,10,6,2,0,7,0,3] [] [] t87808 = true := by
  decide +kernel
def t87807 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t87807_ok : checkTreeNode 12 85 11 [1,4,10,9,0,6,2,0,7,0,3] [] [] t87807 = true := by
  decide +kernel
def t87806 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t87806_ok : checkTreeNode 12 85 11 [1,4,0,9,0,6,2,0,7,0,3] [10] [] t87806 = true := by
  decide +kernel
def t87805 : CertTree := (.conflictDup 1 3 9 11)
theorem t87805_ok : checkTreeNode 12 85 11 [1,4,9,0,0,6,2,0,7,10,3] [] [] t87805 = true := by
  decide +kernel
def t87804 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t87804_ok : checkTreeNode 12 85 11 [1,4,9,0,0,6,2,10,7,0,3] [] [] t87804 = true := by
  decide +kernel
def t87803 : CertTree := (.branch false t124716 [(3,t124717),(7,t124718),(9,t124719)])
theorem t87803_ok : checkTreeNode 12 85 11 [1,4,9,0,10,6,2,0,7,0,3] [] [] t87803 = true := by
  dsimp only [t87803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124716_ok,t124717_ok,t124718_ok,t124719_ok]
  decide +kernel
def t87802 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t87802_ok : checkTreeNode 12 85 11 [1,4,9,10,0,6,2,0,7,0,3] [] [] t87802 = true := by
  decide +kernel
def t87801 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t87801_ok : checkTreeNode 12 85 11 [1,4,9,0,0,6,2,0,7,0,3] [10] [] t87801 = true := by
  decide +kernel
def t87800 : CertTree := (.branch false t124712 [(2,t124713),(4,t124714),(7,t124715)])
theorem t87800_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,0,10,9,3] [] [] t87800 = true := by
  dsimp only [t87800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124712_ok,t124713_ok,t124714_ok,t124715_ok]
  decide +kernel
def t87799 : CertTree := (.conflictDup 6 8 9 11)
theorem t87799_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,10,0,9,3] [] [] t87799 = true := by
  decide +kernel
def t87798 : CertTree := (.dual 10005 [(222,p 0x5d72d0716830a4144a083c718838c2),(445,p 0x5d72d0714830941442083c718838c2)] [])
theorem t87798_ok : checkTreeNode 12 85 11 [1,4,0,7,10,6,2,0,0,9,3] [] [] t87798 = true := by
  decide +kernel
def t87797 : CertTree := (.dual 5 [(1,p 0xba64a0e21061e3148)] [])
theorem t87797_ok : checkTreeNode 12 85 11 [1,4,10,7,0,6,2,0,0,9,3] [] [] t87797 = true := by
  decide +kernel
def t87796 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87796_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,0,0,9,3] [10] [] t87796 = true := by
  decide +kernel
def t87795 : CertTree := (.branch false t124708 [(2,t124709),(4,t124710),(7,t124711)])
theorem t87795_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,0,9,10,3] [] [] t87795 = true := by
  dsimp only [t87795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124708_ok,t124709_ok,t124710_ok,t124711_ok]
  decide +kernel
def t87794 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t87794_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,10,9,0,3] [] [] t87794 = true := by
  decide +kernel
def t87793 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87793_ok : checkTreeNode 12 85 11 [1,4,0,7,10,6,2,0,9,0,3] [] [] t87793 = true := by
  decide +kernel
def t87792 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t87792_ok : checkTreeNode 12 85 11 [1,4,10,7,0,6,2,0,9,0,3] [] [] t87792 = true := by
  decide +kernel
def t87791 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t87791_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,0,9,0,3] [10] [] t87791 = true := by
  decide +kernel
def t87790 : CertTree := (.advance 6 8 t124707)
theorem t87790_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,9,0,10,3] [] [] t87790 = true := by
  dsimp only [t87790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124707_ok]
  decide +kernel
def t87789 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t87789_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,9,10,0,3] [] [] t87789 = true := by
  decide +kernel
def t87788 : CertTree := (.conflictDup 3 5 5 8)
theorem t87788_ok : checkTreeNode 12 85 11 [1,4,0,7,10,6,2,9,0,0,3] [] [] t87788 = true := by
  decide +kernel
def t87787 : CertTree := (.conflictDup 2 4 5 8)
theorem t87787_ok : checkTreeNode 12 85 11 [1,4,10,7,0,6,2,9,0,0,3] [] [] t87787 = true := by
  decide +kernel
def t87786 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t87786_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,2,9,0,0,3] [10] [] t87786 = true := by
  decide +kernel
def t51870 : CertTree := (.advance 9 11 t87823)
theorem t51870_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,2,0,9,7,3] [] [] t51870 = true := by
  dsimp only [t51870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87823_ok]
  decide +kernel
def t51869 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t51869_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,2,9,0,7,3] [] [] t51869 = true := by
  decide +kernel
def t51868 : CertTree := (.advance 9 11 t87822)
theorem t51868_ok : checkTreeNode 12 85 10 [1,4,0,0,9,6,2,0,0,7,3] [] [] t51868 = true := by
  dsimp only [t51868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87822_ok]
  decide +kernel
def t51867 : CertTree := (.advance 9 11 t87821)
theorem t51867_ok : checkTreeNode 12 85 10 [1,4,0,9,0,6,2,0,0,7,3] [] [] t51867 = true := by
  dsimp only [t51867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87821_ok]
  decide +kernel
def t51866 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t51866_ok : checkTreeNode 12 85 10 [1,4,9,0,0,6,2,0,0,7,3] [] [] t51866 = true := by
  decide +kernel
def t51865 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51865_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,2,0,0,7,3] [9] [] t51865 = true := by
  decide +kernel
def t51864 : CertTree := (.branch false t87816 [(2,t87817),(3,t87818),(4,t87819),(7,t87820)])
theorem t51864_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,2,0,7,9,3] [] [] t51864 = true := by
  dsimp only [t51864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87816_ok,t87817_ok,t87818_ok,t87819_ok,t87820_ok]
  decide +kernel
def t51863 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t51863_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,2,9,7,0,3] [] [] t51863 = true := by
  decide +kernel
def t51862 : CertTree := (.branch false t87811 [(2,t87812),(3,t87813),(7,t87814),(9,t87815)])
theorem t51862_ok : checkTreeNode 12 85 10 [1,4,0,0,9,6,2,0,7,0,3] [] [] t51862 = true := by
  dsimp only [t51862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87811_ok,t87812_ok,t87813_ok,t87814_ok,t87815_ok]
  decide +kernel
def t51861 : CertTree := (.branch false t87806 [(2,t87807),(4,t87808),(7,t87809),(9,t87810)])
theorem t51861_ok : checkTreeNode 12 85 10 [1,4,0,9,0,6,2,0,7,0,3] [] [] t51861 = true := by
  dsimp only [t51861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87806_ok,t87807_ok,t87808_ok,t87809_ok,t87810_ok]
  decide +kernel
def t51860 : CertTree := (.branch false t87801 [(3,t87802),(4,t87803),(7,t87804),(9,t87805)])
theorem t51860_ok : checkTreeNode 12 85 10 [1,4,9,0,0,6,2,0,7,0,3] [] [] t51860 = true := by
  dsimp only [t51860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87801_ok,t87802_ok,t87803_ok,t87804_ok,t87805_ok]
  decide +kernel
def t51859 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t51859_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,2,0,7,0,3] [9] [] t51859 = true := by
  decide +kernel
def t51858 : CertTree := (.branch false t87796 [(2,t87797),(4,t87798),(7,t87799),(8,t87800)])
theorem t51858_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,2,0,0,9,3] [] [] t51858 = true := by
  dsimp only [t51858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87796_ok,t87797_ok,t87798_ok,t87799_ok,t87800_ok]
  decide +kernel
def t51857 : CertTree := (.branch false t87791 [(2,t87792),(4,t87793),(7,t87794),(9,t87795)])
theorem t51857_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,2,0,9,0,3] [] [] t51857 = true := by
  dsimp only [t51857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87791_ok,t87792_ok,t87793_ok,t87794_ok,t87795_ok]
  decide +kernel
def t51856 : CertTree := (.branch false t87786 [(2,t87787),(4,t87788),(8,t87789),(9,t87790)])
theorem t51856_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,2,9,0,0,3] [] [] t51856 = true := by
  dsimp only [t51856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87786_ok,t87787_ok,t87788_ok,t87789_ok,t87790_ok]
  decide +kernel
def t51855 : CertTree := (.dual 10004 [(556,p 0x175d72d071683094144a083c718838c2),(277,p 0x5d74c841c420c24418820c2),(1111,p 0x2a4a52)] [])
theorem t51855_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,2,0,0,0,3] [] [] t51855 = true := by
  decide +kernel
def t51854 : CertTree := (.dual 9998 [(227,p 0x175d72d0716831320a40e51872883942),(1137,p 0x2eba64a0e21061e2948),(454,p 0x175d121071a2948)] [])
theorem t51854_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,2,0,0,0,3] [] [] t51854 = true := by
  decide +kernel
def t51853 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t51853_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,2,0,0,0,3] [9] [] t51853 = true := by
  decide +kernel
def t27276 : CertTree := (.branch false t51865 [(2,t51866),(3,t51867),(4,t51868),(7,t51869),(8,t51870)])
theorem t27276_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,2,0,0,7,3] [] [] t27276 = true := by
  dsimp only [t27276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51865_ok,t51866_ok,t51867_ok,t51868_ok,t51869_ok,t51870_ok]
  decide +kernel
def t27275 : CertTree := (.branch false t51859 [(2,t51860),(3,t51861),(4,t51862),(7,t51863),(9,t51864)])
theorem t27275_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,2,0,7,0,3] [] [] t27275 = true := by
  dsimp only [t27275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51859_ok,t51860_ok,t51861_ok,t51862_ok,t51863_ok,t51864_ok]
  decide +kernel
def t27274 : CertTree := (.branch false t51853 [(2,t51854),(4,t51855),(7,t51856),(8,t51857),(9,t51858)])
theorem t27274_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,2,0,0,0,3] [] [] t27274 = true := by
  dsimp only [t27274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51853_ok,t51854_ok,t51855_ok,t51856_ok,t51857_ok,t51858_ok]
  decide +kernel
def t13650 : CertTree := (.advance 5 7 t27276)
theorem t13650_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,2,0,0,7,3] [] [] t13650 = true := by
  dsimp only [t13650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27276_ok]
  decide +kernel
def t13649 : CertTree := (.advance 5 7 t27275)
theorem t13649_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,2,0,7,0,3] [] [] t13649 = true := by
  dsimp only [t13649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27275_ok]
  decide +kernel
def t13648 : CertTree := (.dual 9 [(1,p 0x2eb96940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0xa5282108)] [])
theorem t13648_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,2,7,0,0,3] [] [] t13648 = true := by
  decide +kernel
def t13647 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d061682933c718838c2),(1041,p 0xbae890838b1c318818c2),(209,p 0xba6890838b1c318818c2),(416,p 0x5294)] [])
theorem t13647_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,2,0,0,0,3] [] [] t13647 = true := by
  decide +kernel
def t13646 : CertTree := (.advance 5 7 t27274)
theorem t13646_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,2,0,0,0,3] [] [] t13646 = true := by
  dsimp only [t13646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27274_ok]
  decide +kernel
def t13645 : CertTree := (.dual 10006 [(27,p 0x2ebae5a0e25062278e41872083902),(1462,p 0x2eba64a0e21061e58841842082102),(240,p 0x175d121071e58841842082102),(851,p 0x1755121071e2108),(213,p 0x5a942108162108)] [])
theorem t13645_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,2,0,0,0,3] [] [] t13645 = true := by
  decide +kernel
def t13644 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t13644_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,2,0,0,0,3] [7] [] t13644 = true := by
  decide +kernel
def t6156 : CertTree := (.branch false t13644 [(2,t13645),(3,t13646),(4,t13647),(7,t13648),(8,t13649),(9,t13650)])
theorem t6156_ok : checkTreeNode 12 85 7 [1,4,0,0,0,6,2,0,0,0,3] [] [] t6156 = true := by
  dsimp only [t6156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13644_ok,t13645_ok,t13646_ok,t13647_ok,t13648_ok,t13649_ok,t13650_ok]
  decide +kernel
end Pure12L85
