import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208692 : CertTree := (.conflictDup 3 6 7 10)
theorem t208692_ok : checkTreeNode 12 85 16 [1,6,0,4,12,9,5,15,2,8,3] [] [] t208692 = true := by
  decide +kernel
def t208691 : CertTree := (.conflictDup 0 4 4 7)
theorem t208691_ok : checkTreeNode 12 85 16 [1,6,15,4,12,9,5,0,2,8,3] [] [] t208691 = true := by
  decide +kernel
def t208690 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208690_ok : checkTreeNode 12 85 16 [1,6,0,4,12,9,5,0,2,8,3] [15] [] t208690 = true := by
  decide +kernel
def t208689 : CertTree := (.conflictDup 1 4 6 9)
theorem t208689_ok : checkTreeNode 12 85 16 [1,6,12,4,0,9,5,15,2,8,3] [] [] t208689 = true := by
  decide +kernel
def t208688 : CertTree := (.conflictDup 0 3 3 5)
theorem t208688_ok : checkTreeNode 12 85 16 [1,6,12,4,15,9,5,0,2,8,3] [] [] t208688 = true := by
  decide +kernel
def t208687 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208687_ok : checkTreeNode 12 85 16 [1,6,12,4,0,9,5,0,2,8,3] [15] [] t208687 = true := by
  decide +kernel
def t203065 : CertTree := (.dual 11 [(1,p 0x2c418820c2),(4,p 0x18c6)] [])
theorem t203065_ok : checkTreeNode 12 85 15 [1,5,0,11,4,13,8,14,2,7,3] [] [] t203065 = true := by
  decide +kernel
def t203064 : CertTree := (.conflictDup 2 4 4 7)
theorem t203064_ok : checkTreeNode 12 85 15 [1,5,14,11,4,13,8,0,2,7,3] [] [] t203064 = true := by
  decide +kernel
def t203063 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203063_ok : checkTreeNode 12 85 15 [1,5,0,11,4,13,8,0,2,7,3] [14] [] t203063 = true := by
  decide +kernel
def t203062 : CertTree := (.branch false t208690 [(2,t208691),(7,t208692)])
theorem t203062_ok : checkTreeNode 12 85 15 [1,6,0,4,12,9,5,0,2,8,3] [] [] t203062 = true := by
  dsimp only [t203062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208690_ok,t208691_ok,t208692_ok]
  decide +kernel
def t203061 : CertTree := (.branch false t208687 [(4,t208688),(7,t208689)])
theorem t203061_ok : checkTreeNode 12 85 15 [1,6,12,4,0,9,5,0,2,8,3] [] [] t203061 = true := by
  dsimp only [t203061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208687_ok,t208688_ok,t208689_ok]
  decide +kernel
def t190065 : CertTree := (.conflictDup 3 5 7 9)
theorem t190065_ok : checkTreeNode 12 85 14 [1,5,0,11,4,0,8,13,2,7,3] [] [] t190065 = true := by
  decide +kernel
def t190064 : CertTree := (.branch false t203063 [(2,t203064),(7,t203065)])
theorem t190064_ok : checkTreeNode 12 85 14 [1,5,0,11,4,13,8,0,2,7,3] [] [] t190064 = true := by
  dsimp only [t190064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203063_ok,t203064_ok,t203065_ok]
  decide +kernel
def t190063 : CertTree := (.dual 2 [(1,p 0x25081a318a)] [])
theorem t190063_ok : checkTreeNode 12 85 14 [1,5,13,11,4,0,8,0,2,7,3] [] [] t190063 = true := by
  decide +kernel
def t190062 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t190062_ok : checkTreeNode 12 85 14 [1,5,0,11,4,0,8,0,2,7,3] [13] [] t190062 = true := by
  decide +kernel
def t190061 : CertTree := (.advance 5 7 t203062)
theorem t190061_ok : checkTreeNode 12 85 14 [1,6,0,4,12,9,5,0,2,8,3] [] [] t190061 = true := by
  dsimp only [t190061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203062_ok]
  decide +kernel
def t190060 : CertTree := (.advance 5 7 t203061)
theorem t190060_ok : checkTreeNode 12 85 14 [1,6,12,4,0,9,5,0,2,8,3] [] [] t190060 = true := by
  dsimp only [t190060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203061_ok]
  decide +kernel
def t164092 : CertTree := (.branch false t190062 [(2,t190063),(5,t190064),(7,t190065)])
theorem t164092_ok : checkTreeNode 12 85 13 [1,5,0,11,4,0,8,0,2,7,3] [] [] t164092 = true := by
  dsimp only [t164092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190062_ok,t190063_ok,t190064_ok,t190065_ok]
  decide +kernel
def t164091 : CertTree := (.conflictDup 5 7 7 9)
theorem t164091_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,5,12,2,8,3] [] [] t164091 = true := by
  decide +kernel
def t164090 : CertTree := (.advance 8 11 t190061)
theorem t164090_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,5,0,2,8,3] [] [] t164090 = true := by
  dsimp only [t164090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190061_ok]
  decide +kernel
def t164089 : CertTree := (.advance 8 11 t190060)
theorem t164089_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,5,0,2,8,3] [] [] t164089 = true := by
  dsimp only [t164089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190060_ok]
  decide +kernel
def t164088 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164088_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,5,0,2,8,3] [12] [] t164088 = true := by
  decide +kernel
def t126648 : CertTree := (.dual 10 [(1,p 0x88e628d2c418820c2),(1,p 0x78e628b1c318818c2)] [])
theorem t126648_ok : checkTreeNode 12 85 12 [1,5,0,0,4,0,8,11,2,7,3] [] [] t126648 = true := by
  decide +kernel
def t126647 : CertTree := (.dual 4 [(1,p 0x12840b1c318818c2),(1,p 0x25081618c6)] [])
theorem t126647_ok : checkTreeNode 12 85 12 [1,5,0,0,4,11,8,0,2,7,3] [] [] t126647 = true := by
  decide +kernel
def t126646 : CertTree := (.advance 8 11 t164092)
theorem t126646_ok : checkTreeNode 12 85 12 [1,5,0,11,4,0,8,0,2,7,3] [] [] t126646 = true := by
  dsimp only [t126646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164092_ok]
  decide +kernel
def t126645 : CertTree := (.dual 4 [(1,p 0x4a103c63142908),(1,p 0x1284063182908)] [])
theorem t126645_ok : checkTreeNode 12 85 12 [1,5,11,0,4,0,8,0,2,7,3] [] [] t126645 = true := by
  decide +kernel
def t126644 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t126644_ok : checkTreeNode 12 85 12 [1,5,0,0,4,0,8,0,2,7,3] [11] [] t126644 = true := by
  decide +kernel
def t126643 : CertTree := (.conflictDup 3 5 9 11)
theorem t126643_ok : checkTreeNode 12 85 12 [1,5,0,10,4,8,0,7,2,11,3] [] [] t126643 = true := by
  decide +kernel
def t126642 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t126642_ok : checkTreeNode 12 85 12 [1,5,0,10,4,8,11,7,2,0,3] [] [] t126642 = true := by
  decide +kernel
def t126641 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t126641_ok : checkTreeNode 12 85 12 [1,5,11,10,4,8,0,7,2,0,3] [] [] t126641 = true := by
  decide +kernel
def t126640 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126640_ok : checkTreeNode 12 85 12 [1,5,0,10,4,8,0,7,2,0,3] [11] [] t126640 = true := by
  decide +kernel
def t126639 : CertTree := (.conflictDup 0 3 8 11)
theorem t126639_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,0,7,2,11,3] [] [] t126639 = true := by
  decide +kernel
def t126638 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t126638_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,11,7,2,0,3] [] [] t126638 = true := by
  decide +kernel
def t126637 : CertTree := (.conflictDup 1 3 3 5)
theorem t126637_ok : checkTreeNode 12 85 12 [1,5,10,11,4,8,0,7,2,0,3] [] [] t126637 = true := by
  decide +kernel
def t126636 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t126636_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,0,7,2,0,3] [11] [] t126636 = true := by
  decide +kernel
def t126635 : CertTree := (.branch false t164088 [(2,t164089),(4,t164090),(7,t164091)])
theorem t126635_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,5,0,2,8,3] [] [] t126635 = true := by
  dsimp only [t126635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164088_ok,t164089_ok,t164090_ok,t164091_ok]
  decide +kernel
def t89812 : CertTree := (.branch false t126644 [(2,t126645),(3,t126646),(5,t126647),(7,t126648)])
theorem t89812_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,8,0,2,7,3] [] [] t89812 = true := by
  dsimp only [t89812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126644_ok,t126645_ok,t126646_ok,t126647_ok,t126648_ok]
  decide +kernel
def t89811 : CertTree := (.conflictDup 4 6 8 10)
theorem t89811_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,0,7,2,10,3] [] [] t89811 = true := by
  decide +kernel
def t89810 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t89810_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,10,7,2,0,3] [] [] t89810 = true := by
  decide +kernel
def t89809 : CertTree := (.branch false t126640 [(2,t126641),(6,t126642),(9,t126643)])
theorem t89809_ok : checkTreeNode 12 85 11 [1,5,0,10,4,8,0,7,2,0,3] [] [] t89809 = true := by
  dsimp only [t89809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126640_ok,t126641_ok,t126642_ok,t126643_ok]
  decide +kernel
def t89808 : CertTree := (.branch false t126636 [(3,t126637),(6,t126638),(9,t126639)])
theorem t89808_ok : checkTreeNode 12 85 11 [1,5,10,0,4,8,0,7,2,0,3] [] [] t89808 = true := by
  dsimp only [t89808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126636_ok,t126637_ok,t126638_ok,t126639_ok]
  decide +kernel
def t89807 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t89807_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,0,7,2,0,3] [10] [] t89807 = true := by
  decide +kernel
def t89806 : CertTree := (.conflictDup 3 5 9 11)
theorem t89806_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,7,0,2,10,3] [] [] t89806 = true := by
  decide +kernel
def t89805 : CertTree := (.conflictDup 4 6 7 9)
theorem t89805_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,7,10,2,0,3] [] [] t89805 = true := by
  decide +kernel
def t89804 : CertTree := (.conflictDup 1 3 5 7)
theorem t89804_ok : checkTreeNode 12 85 11 [1,5,10,9,4,8,7,0,2,0,3] [] [] t89804 = true := by
  decide +kernel
def t89803 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89803_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,7,0,2,0,3] [10] [] t89803 = true := by
  decide +kernel
def t89802 : CertTree := (.conflictDup 4 6 9 11)
theorem t89802_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,7,0,2,10,3] [] [] t89802 = true := by
  decide +kernel
def t89801 : CertTree := (.conflictDup 3 5 7 9)
theorem t89801_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,7,10,2,0,3] [] [] t89801 = true := by
  decide +kernel
def t89800 : CertTree := (.conflictDup 0 3 5 7)
theorem t89800_ok : checkTreeNode 12 85 11 [1,5,10,8,4,9,7,0,2,0,3] [] [] t89800 = true := by
  decide +kernel
def t89799 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89799_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,7,0,2,0,3] [10] [] t89799 = true := by
  decide +kernel
def t89798 : CertTree := (.conflictDup 3 5 9 11)
theorem t89798_ok : checkTreeNode 12 85 11 [1,5,0,9,4,7,8,0,2,10,3] [] [] t89798 = true := by
  decide +kernel
def t89797 : CertTree := (.conflictDup 3 6 6 9)
theorem t89797_ok : checkTreeNode 12 85 11 [1,5,0,9,4,7,8,10,2,0,3] [] [] t89797 = true := by
  decide +kernel
def t89796 : CertTree := (.conflictDup 1 3 5 7)
theorem t89796_ok : checkTreeNode 12 85 11 [1,5,10,9,4,7,8,0,2,0,3] [] [] t89796 = true := by
  decide +kernel
def t89795 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89795_ok : checkTreeNode 12 85 11 [1,5,0,9,4,7,8,0,2,0,3] [10] [] t89795 = true := by
  decide +kernel
def t89794 : CertTree := (.conflictDup 3 5 8 10)
theorem t89794_ok : checkTreeNode 12 85 11 [1,5,0,8,4,7,9,0,2,10,3] [] [] t89794 = true := by
  decide +kernel
def t89793 : CertTree := (.conflictDup 3 5 7 9)
theorem t89793_ok : checkTreeNode 12 85 11 [1,5,0,8,4,7,9,10,2,0,3] [] [] t89793 = true := by
  decide +kernel
def t89792 : CertTree := (.conflictDup 0 3 5 7)
theorem t89792_ok : checkTreeNode 12 85 11 [1,5,10,8,4,7,9,0,2,0,3] [] [] t89792 = true := by
  decide +kernel
def t89791 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89791_ok : checkTreeNode 12 85 11 [1,5,0,8,4,7,9,0,2,0,3] [10] [] t89791 = true := by
  decide +kernel
def t89790 : CertTree := (.conflictDup 4 6 9 11)
theorem t89790_ok : checkTreeNode 12 85 11 [1,5,0,7,4,9,8,0,2,10,3] [] [] t89790 = true := by
  decide +kernel
def t89789 : CertTree := (.conflictDup 3 6 6 9)
theorem t89789_ok : checkTreeNode 12 85 11 [1,5,0,7,4,9,8,10,2,0,3] [] [] t89789 = true := by
  decide +kernel
def t89788 : CertTree := (.conflictDup 2 4 5 7)
theorem t89788_ok : checkTreeNode 12 85 11 [1,5,10,7,4,9,8,0,2,0,3] [] [] t89788 = true := by
  decide +kernel
def t89787 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89787_ok : checkTreeNode 12 85 11 [1,5,0,7,4,9,8,0,2,0,3] [10] [] t89787 = true := by
  decide +kernel
def t89786 : CertTree := (.conflictDup 4 6 8 10)
theorem t89786_ok : checkTreeNode 12 85 11 [1,5,0,7,4,8,9,0,2,10,3] [] [] t89786 = true := by
  decide +kernel
def t89785 : CertTree := (.conflictDup 4 6 7 9)
theorem t89785_ok : checkTreeNode 12 85 11 [1,5,0,7,4,8,9,10,2,0,3] [] [] t89785 = true := by
  decide +kernel
def t89784 : CertTree := (.conflictDup 2 4 5 7)
theorem t89784_ok : checkTreeNode 12 85 11 [1,5,10,7,4,8,9,0,2,0,3] [] [] t89784 = true := by
  decide +kernel
def t89783 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89783_ok : checkTreeNode 12 85 11 [1,5,0,7,4,8,9,0,2,0,3] [10] [] t89783 = true := by
  decide +kernel
def t89782 : CertTree := (.advance 9 11 t126635)
theorem t89782_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,5,0,2,8,3] [] [] t89782 = true := by
  dsimp only [t89782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126635_ok]
  decide +kernel
def t89781 : CertTree := (.conflictDup 7 9 9 11)
theorem t89781_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,5,10,2,9,3] [] [] t89781 = true := by
  decide +kernel
def t89780 : CertTree := (.conflictDup 3 5 8 11)
theorem t89780_ok : checkTreeNode 12 85 11 [1,6,0,4,10,8,5,0,2,9,3] [] [] t89780 = true := by
  decide +kernel
def t89779 : CertTree := (.conflictDup 2 4 8 11)
theorem t89779_ok : checkTreeNode 12 85 11 [1,6,10,4,0,8,5,0,2,9,3] [] [] t89779 = true := by
  decide +kernel
def t89778 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89778_ok : checkTreeNode 12 85 11 [1,6,0,4,0,8,5,0,2,9,3] [10] [] t89778 = true := by
  decide +kernel
def t89777 : CertTree := (.conflictDup 3 5 8 10)
theorem t89777_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,5,0,2,10,3] [] [] t89777 = true := by
  decide +kernel
def t89776 : CertTree := (.conflictDup 3 5 7 9)
theorem t89776_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,5,10,2,0,3] [] [] t89776 = true := by
  decide +kernel
def t89775 : CertTree := (.conflictDup 2 4 5 7)
theorem t89775_ok : checkTreeNode 12 85 11 [1,6,10,4,8,9,5,0,2,0,3] [] [] t89775 = true := by
  decide +kernel
def t89774 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89774_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,5,0,2,0,3] [10] [] t89774 = true := by
  decide +kernel
def t54027 : CertTree := (.advance 9 11 t89812)
theorem t54027_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,8,0,2,7,3] [] [] t54027 = true := by
  dsimp only [t54027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89812_ok]
  decide +kernel
def t54026 : CertTree := (.branch false t89807 [(2,t89808),(3,t89809),(6,t89810),(9,t89811)])
theorem t54026_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,7,2,0,3] [] [] t54026 = true := by
  dsimp only [t54026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89807_ok,t89808_ok,t89809_ok,t89810_ok,t89811_ok]
  decide +kernel
def t54025 : CertTree := (.conflictDup 7 9 9 11)
theorem t54025_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,7,9,2,8,3] [] [] t54025 = true := by
  decide +kernel
def t54024 : CertTree := (.conflictDup 4 6 8 11)
theorem t54024_ok : checkTreeNode 12 85 10 [1,5,0,0,4,9,7,0,2,8,3] [] [] t54024 = true := by
  decide +kernel
def t54023 : CertTree := (.conflictDup 3 5 8 11)
theorem t54023_ok : checkTreeNode 12 85 10 [1,5,0,9,4,0,7,0,2,8,3] [] [] t54023 = true := by
  decide +kernel
def t54022 : CertTree := (.dual 2 [(1,p 0x4a103463142908)] [])
theorem t54022_ok : checkTreeNode 12 85 10 [1,5,9,0,4,0,7,0,2,8,3] [] [] t54022 = true := by
  decide +kernel
def t54021 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54021_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,7,0,2,8,3] [9] [] t54021 = true := by
  decide +kernel
def t54020 : CertTree := (.conflictDup 4 6 9 11)
theorem t54020_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,7,0,2,9,3] [] [] t54020 = true := by
  decide +kernel
def t54019 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t54019_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,7,9,2,0,3] [] [] t54019 = true := by
  decide +kernel
def t54018 : CertTree := (.branch false t89803 [(2,t89804),(7,t89805),(9,t89806)])
theorem t54018_ok : checkTreeNode 12 85 10 [1,5,0,9,4,8,7,0,2,0,3] [] [] t54018 = true := by
  dsimp only [t54018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89803_ok,t89804_ok,t89805_ok,t89806_ok]
  decide +kernel
def t54017 : CertTree := (.conflictDup 0 3 5 7)
theorem t54017_ok : checkTreeNode 12 85 10 [1,5,9,0,4,8,7,0,2,0,3] [] [] t54017 = true := by
  decide +kernel
def t54016 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t54016_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,7,0,2,0,3] [9] [] t54016 = true := by
  decide +kernel
def t54015 : CertTree := (.conflictDup 3 5 9 11)
theorem t54015_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,7,0,2,9,3] [] [] t54015 = true := by
  decide +kernel
def t54014 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t54014_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,7,9,2,0,3] [] [] t54014 = true := by
  decide +kernel
def t54013 : CertTree := (.branch false t89799 [(2,t89800),(7,t89801),(9,t89802)])
theorem t54013_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,7,0,2,0,3] [] [] t54013 = true := by
  dsimp only [t54013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89799_ok,t89800_ok,t89801_ok,t89802_ok]
  decide +kernel
def t54012 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t54012_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,7,0,2,0,3] [] [] t54012 = true := by
  decide +kernel
def t54011 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54011_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,7,0,2,0,3] [9] [] t54011 = true := by
  decide +kernel
def t54010 : CertTree := (.conflictDup 0 3 8 11)
theorem t54010_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,0,2,9,3] [] [] t54010 = true := by
  decide +kernel
def t54009 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t54009_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,9,2,0,3] [] [] t54009 = true := by
  decide +kernel
def t54008 : CertTree := (.conflictDup 1 3 4 6)
theorem t54008_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,7,0,2,0,3] [] [] t54008 = true := by
  decide +kernel
def t54007 : CertTree := (.conflictDup 1 3 3 5)
theorem t54007_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,7,0,2,0,3] [] [] t54007 = true := by
  decide +kernel
def t54006 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t54006_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,7,0,2,0,3] [9] [] t54006 = true := by
  decide +kernel
def t54005 : CertTree := (.conflictDup 4 6 8 10)
theorem t54005_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,0,8,2,9,3] [] [] t54005 = true := by
  decide +kernel
def t54004 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t54004_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,9,8,2,0,3] [] [] t54004 = true := by
  decide +kernel
def t54003 : CertTree := (.dual 40 [(3,p 0xb96a48b520b92730939439c834618830c2),(4,p 0xb96a48739c18c6)] [])
theorem t54003_ok : checkTreeNode 12 85 10 [1,5,0,9,4,7,0,8,2,0,3] [] [] t54003 = true := by
  decide +kernel
def t54002 : CertTree := (.dual 11 [(1,p 0xb96a48b520a92730939468c41852082902),(1,p 0xb96a48739c2108)] [])
theorem t54002_ok : checkTreeNode 12 85 10 [1,5,9,0,4,7,0,8,2,0,3] [] [] t54002 = true := by
  decide +kernel
def t54001 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t54001_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,0,8,2,0,3] [9] [] t54001 = true := by
  decide +kernel
def t54000 : CertTree := (.conflictDup 4 6 8 10)
theorem t54000_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,8,0,2,9,3] [] [] t54000 = true := by
  decide +kernel
def t53999 : CertTree := (.conflictDup 4 6 7 9)
theorem t53999_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,8,9,2,0,3] [] [] t53999 = true := by
  decide +kernel
def t53998 : CertTree := (.branch false t89795 [(2,t89796),(7,t89797),(9,t89798)])
theorem t53998_ok : checkTreeNode 12 85 10 [1,5,0,9,4,7,8,0,2,0,3] [] [] t53998 = true := by
  dsimp only [t53998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89795_ok,t89796_ok,t89797_ok,t89798_ok]
  decide +kernel
def t53997 : CertTree := (.conflictDup 0 3 5 7)
theorem t53997_ok : checkTreeNode 12 85 10 [1,5,9,0,4,7,8,0,2,0,3] [] [] t53997 = true := by
  decide +kernel
def t53996 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53996_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,8,0,2,0,3] [9] [] t53996 = true := by
  decide +kernel
def t53995 : CertTree := (.conflictDup 3 5 9 11)
theorem t53995_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,0,2,9,3] [] [] t53995 = true := by
  decide +kernel
def t53994 : CertTree := (.conflictDup 4 6 7 9)
theorem t53994_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,9,2,0,3] [] [] t53994 = true := by
  decide +kernel
def t53993 : CertTree := (.branch false t89791 [(2,t89792),(7,t89793),(9,t89794)])
theorem t53993_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,9,0,2,0,3] [] [] t53993 = true := by
  dsimp only [t53993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89791_ok,t89792_ok,t89793_ok,t89794_ok]
  decide +kernel
def t53992 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t53992_ok : checkTreeNode 12 85 10 [1,5,9,8,4,7,0,0,2,0,3] [] [] t53992 = true := by
  decide +kernel
def t53991 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53991_ok : checkTreeNode 12 85 10 [1,5,0,8,4,7,0,0,2,0,3] [9] [] t53991 = true := by
  decide +kernel
def t53990 : CertTree := (.conflictDup 0 3 8 11)
theorem t53990_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,0,2,9,3] [] [] t53990 = true := by
  decide +kernel
def t53989 : CertTree := (.conflictDup 4 6 7 9)
theorem t53989_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,9,2,0,3] [] [] t53989 = true := by
  decide +kernel
def t53988 : CertTree := (.dual 10004 [(556,p 0xb96a4972d0712830941478c41862083102),(277,p 0x2e5a924c941c2908),(1111,p 0xb96a4894202908)] [])
theorem t53988_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,9,0,2,0,3] [] [] t53988 = true := by
  decide +kernel
def t53987 : CertTree := (.conflictDup 1 3 3 5)
theorem t53987_ok : checkTreeNode 12 85 10 [1,5,8,9,4,7,0,0,2,0,3] [] [] t53987 = true := by
  decide +kernel
def t53986 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t53986_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,0,2,0,3] [9] [] t53986 = true := by
  decide +kernel
def t53985 : CertTree := (.conflictDup 3 5 8 10)
theorem t53985_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,8,0,2,9,3] [] [] t53985 = true := by
  decide +kernel
def t53984 : CertTree := (.conflictDup 3 5 7 9)
theorem t53984_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,8,9,2,0,3] [] [] t53984 = true := by
  decide +kernel
def t53983 : CertTree := (.branch false t89787 [(2,t89788),(7,t89789),(9,t89790)])
theorem t53983_ok : checkTreeNode 12 85 10 [1,5,0,7,4,9,8,0,2,0,3] [] [] t53983 = true := by
  dsimp only [t53983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89787_ok,t89788_ok,t89789_ok,t89790_ok]
  decide +kernel
def t53982 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53982_ok : checkTreeNode 12 85 10 [1,5,9,7,4,0,8,0,2,0,3] [] [] t53982 = true := by
  decide +kernel
def t53981 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53981_ok : checkTreeNode 12 85 10 [1,5,0,7,4,0,8,0,2,0,3] [9] [] t53981 = true := by
  decide +kernel
def t53980 : CertTree := (.conflictDup 4 6 9 11)
theorem t53980_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,0,2,9,3] [] [] t53980 = true := by
  decide +kernel
def t53979 : CertTree := (.conflictDup 3 5 7 9)
theorem t53979_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,9,2,0,3] [] [] t53979 = true := by
  decide +kernel
def t53978 : CertTree := (.branch false t89783 [(2,t89784),(7,t89785),(9,t89786)])
theorem t53978_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,9,0,2,0,3] [] [] t53978 = true := by
  dsimp only [t53978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89783_ok,t89784_ok,t89785_ok,t89786_ok]
  decide +kernel
def t53977 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t53977_ok : checkTreeNode 12 85 10 [1,5,9,7,4,8,0,0,2,0,3] [] [] t53977 = true := by
  decide +kernel
def t53976 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53976_ok : checkTreeNode 12 85 10 [1,5,0,7,4,8,0,0,2,0,3] [9] [] t53976 = true := by
  decide +kernel
def t53975 : CertTree := (.conflictDup 1 3 9 11)
theorem t53975_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,0,2,9,3] [] [] t53975 = true := by
  decide +kernel
def t53974 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t53974_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,9,2,0,3] [] [] t53974 = true := by
  decide +kernel
def t53973 : CertTree := (.conflictDup 0 3 4 6)
theorem t53973_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,8,0,2,0,3] [] [] t53973 = true := by
  decide +kernel
def t53972 : CertTree := (.conflictDup 0 3 3 5)
theorem t53972_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,8,0,2,0,3] [] [] t53972 = true := by
  decide +kernel
def t53971 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53971_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,0,2,0,3] [9] [] t53971 = true := by
  decide +kernel
def t53970 : CertTree := (.conflictDup 5 7 8 10)
theorem t53970_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,5,0,2,9,3] [] [] t53970 = true := by
  decide +kernel
def t53969 : CertTree := (.conflictDup 5 7 7 9)
theorem t53969_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,5,9,2,0,3] [] [] t53969 = true := by
  decide +kernel
def t53968 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t53968_ok : checkTreeNode 12 85 10 [1,7,0,4,9,6,5,0,2,0,3] [] [] t53968 = true := by
  decide +kernel
def t53967 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53967_ok : checkTreeNode 12 85 10 [1,7,9,4,0,6,5,0,2,0,3] [] [] t53967 = true := by
  decide +kernel
def t53966 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53966_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,5,0,2,0,3] [9] [] t53966 = true := by
  decide +kernel
def t53965 : CertTree := (.conflictDup 7 9 9 11)
theorem t53965_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,5,9,2,8,3] [] [] t53965 = true := by
  decide +kernel
def t53964 : CertTree := (.advance 8 10 t89782)
theorem t53964_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,5,0,2,8,3] [] [] t53964 = true := by
  dsimp only [t53964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89782_ok]
  decide +kernel
def t53963 : CertTree := (.conflictDup 3 5 8 11)
theorem t53963_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,5,0,2,8,3] [] [] t53963 = true := by
  decide +kernel
def t53962 : CertTree := (.conflictDup 2 4 8 11)
theorem t53962_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,5,0,2,8,3] [] [] t53962 = true := by
  decide +kernel
def t53961 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53961_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,5,0,2,8,3] [9] [] t53961 = true := by
  decide +kernel
def t53960 : CertTree := (.branch false t89778 [(2,t89779),(4,t89780),(7,t89781)])
theorem t53960_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,5,0,2,9,3] [] [] t53960 = true := by
  dsimp only [t53960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89778_ok,t89779_ok,t89780_ok,t89781_ok]
  decide +kernel
def t53959 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53959_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,5,9,2,0,3] [] [] t53959 = true := by
  decide +kernel
def t53958 : CertTree := (.conflictDup 3 5 5 7)
theorem t53958_ok : checkTreeNode 12 85 10 [1,6,0,4,9,8,5,0,2,0,3] [] [] t53958 = true := by
  decide +kernel
def t53957 : CertTree := (.conflictDup 2 4 5 7)
theorem t53957_ok : checkTreeNode 12 85 10 [1,6,9,4,0,8,5,0,2,0,3] [] [] t53957 = true := by
  decide +kernel
def t53956 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53956_ok : checkTreeNode 12 85 10 [1,6,0,4,0,8,5,0,2,0,3] [9] [] t53956 = true := by
  decide +kernel
def t53955 : CertTree := (.conflictDup 3 5 9 11)
theorem t53955_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,5,0,2,9,3] [] [] t53955 = true := by
  decide +kernel
def t53954 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53954_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,5,9,2,0,3] [] [] t53954 = true := by
  decide +kernel
def t53953 : CertTree := (.branch false t89774 [(2,t89775),(7,t89776),(9,t89777)])
theorem t53953_ok : checkTreeNode 12 85 10 [1,6,0,4,8,9,5,0,2,0,3] [] [] t53953 = true := by
  dsimp only [t53953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89774_ok,t89775_ok,t89776_ok,t89777_ok]
  decide +kernel
def t53952 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53952_ok : checkTreeNode 12 85 10 [1,6,9,4,8,0,5,0,2,0,3] [] [] t53952 = true := by
  decide +kernel
def t53951 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53951_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,5,0,2,0,3] [9] [] t53951 = true := by
  decide +kernel
def t28772 : CertTree := (.conflictDup 7 9 9 11)
theorem t28772_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,8,2,7,3] [] [] t28772 = true := by
  decide +kernel
def t28771 : CertTree := (.advance 8 10 t54027)
theorem t28771_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,0,2,7,3] [] [] t28771 = true := by
  dsimp only [t28771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54027_ok]
  decide +kernel
def t28770 : CertTree := (.conflictDup 4 6 8 11)
theorem t28770_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,0,2,7,3] [] [] t28770 = true := by
  decide +kernel
def t28769 : CertTree := (.conflictDup 3 5 8 11)
theorem t28769_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,0,2,7,3] [] [] t28769 = true := by
  decide +kernel
def t28768 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t28768_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,0,2,7,3] [] [] t28768 = true := by
  decide +kernel
def t28767 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t28767_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,0,2,7,3] [8] [] t28767 = true := by
  decide +kernel
def t28766 : CertTree := (.dual 4 [(1,p 0x2678c628d24318818c2)] [])
theorem t28766_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,7,2,8,3] [] [] t28766 = true := by
  decide +kernel
def t28765 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28765_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,7,2,0,3] [] [] t28765 = true := by
  decide +kernel
def t28764 : CertTree := (.advance 7 9 t54026)
theorem t28764_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,7,2,0,3] [] [] t28764 = true := by
  dsimp only [t28764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54026_ok]
  decide +kernel
def t28763 : CertTree := (.dual 10003 [(556,p 0x172d4916a4174c9314398834518828c2),(555,p 0x172d4916a4133c731431882c418820c2),(556,p 0xb96a48f34631418c6)] [])
theorem t28763_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,7,2,0,3] [] [] t28763 = true := by
  decide +kernel
def t28762 : CertTree := (.dual 10000 [(714,p 0x172d4916a4174c931468c41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb96a48f3463142108)] [])
theorem t28762_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,7,2,0,3] [] [] t28762 = true := by
  decide +kernel
def t28761 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t28761_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,7,2,0,3] [8] [] t28761 = true := by
  decide +kernel
def t28760 : CertTree := (.branch false t54021 [(2,t54022),(3,t54023),(5,t54024),(7,t54025)])
theorem t28760_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,0,2,8,3] [] [] t28760 = true := by
  dsimp only [t28760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54021_ok,t54022_ok,t54023_ok,t54024_ok,t54025_ok]
  decide +kernel
def t28759 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28759_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,8,2,0,3] [] [] t28759 = true := by
  decide +kernel
def t28758 : CertTree := (.branch false t54016 [(2,t54017),(3,t54018),(7,t54019),(9,t54020)])
theorem t28758_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,7,0,2,0,3] [] [] t28758 = true := by
  dsimp only [t28758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54016_ok,t54017_ok,t54018_ok,t54019_ok,t54020_ok]
  decide +kernel
def t28757 : CertTree := (.branch false t54011 [(2,t54012),(5,t54013),(7,t54014),(9,t54015)])
theorem t28757_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,7,0,2,0,3] [] [] t28757 = true := by
  dsimp only [t28757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54011_ok,t54012_ok,t54013_ok,t54014_ok,t54015_ok]
  decide +kernel
def t28756 : CertTree := (.branch false t54006 [(3,t54007),(5,t54008),(7,t54009),(9,t54010)])
theorem t28756_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,7,0,2,0,3] [] [] t28756 = true := by
  dsimp only [t28756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54006_ok,t54007_ok,t54008_ok,t54009_ok,t54010_ok]
  decide +kernel
def t28755 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28755_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,0,2,0,3] [8] [] t28755 = true := by
  decide +kernel
def t28754 : CertTree := (.conflictDup 4 6 9 11)
theorem t28754_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,0,2,8,3] [] [] t28754 = true := by
  decide +kernel
def t28753 : CertTree := (.branch false t54001 [(2,t54002),(3,t54003),(6,t54004),(9,t54005)])
theorem t28753_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,8,2,0,3] [] [] t28753 = true := by
  dsimp only [t28753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54001_ok,t54002_ok,t54003_ok,t54004_ok,t54005_ok]
  decide +kernel
def t28752 : CertTree := (.branch false t53996 [(2,t53997),(3,t53998),(7,t53999),(9,t54000)])
theorem t28752_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,8,0,2,0,3] [] [] t28752 = true := by
  dsimp only [t28752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53996_ok,t53997_ok,t53998_ok,t53999_ok,t54000_ok]
  decide +kernel
def t28751 : CertTree := (.branch false t53991 [(2,t53992),(6,t53993),(7,t53994),(9,t53995)])
theorem t28751_ok : checkTreeNode 12 85 9 [1,5,0,8,4,7,0,0,2,0,3] [] [] t28751 = true := by
  dsimp only [t28751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53991_ok,t53992_ok,t53993_ok,t53994_ok,t53995_ok]
  decide +kernel
def t28750 : CertTree := (.branch false t53986 [(3,t53987),(6,t53988),(7,t53989),(9,t53990)])
theorem t28750_ok : checkTreeNode 12 85 9 [1,5,8,0,4,7,0,0,2,0,3] [] [] t28750 = true := by
  dsimp only [t28750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53986_ok,t53987_ok,t53988_ok,t53989_ok,t53990_ok]
  decide +kernel
def t28749 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28749_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,0,2,0,3] [8] [] t28749 = true := by
  decide +kernel
def t28748 : CertTree := (.conflictDup 3 5 9 11)
theorem t28748_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,0,2,8,3] [] [] t28748 = true := by
  decide +kernel
def t28747 : CertTree := (.dual 10003 [(556,p 0x172d4916a4174c9314398834518828c2),(555,p 0x172d4916a4133c731431882c418820c2),(556,p 0xb96a48f34631418c6)] [])
theorem t28747_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,8,2,0,3] [] [] t28747 = true := by
  decide +kernel
def t28746 : CertTree := (.branch false t53981 [(2,t53982),(5,t53983),(7,t53984),(9,t53985)])
theorem t28746_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,8,0,2,0,3] [] [] t28746 = true := by
  dsimp only [t28746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53981_ok,t53982_ok,t53983_ok,t53984_ok,t53985_ok]
  decide +kernel
def t28745 : CertTree := (.branch false t53976 [(2,t53977),(6,t53978),(7,t53979),(9,t53980)])
theorem t28745_ok : checkTreeNode 12 85 9 [1,5,0,7,4,8,0,0,2,0,3] [] [] t28745 = true := by
  dsimp only [t28745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53976_ok,t53977_ok,t53978_ok,t53979_ok,t53980_ok]
  decide +kernel
def t28744 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28744_ok : checkTreeNode 12 85 9 [1,5,8,7,4,0,0,0,2,0,3] [] [] t28744 = true := by
  decide +kernel
def t28743 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28743_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,0,2,0,3] [8] [] t28743 = true := by
  decide +kernel
def t28742 : CertTree := (.conflictDup 0 3 8 11)
theorem t28742_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,0,2,8,3] [] [] t28742 = true := by
  decide +kernel
def t28741 : CertTree := (.dual 10000 [(714,p 0x172d4916a4174c931468c41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb96a48f3463142108)] [])
theorem t28741_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,8,2,0,3] [] [] t28741 = true := by
  decide +kernel
def t28740 : CertTree := (.branch false t53971 [(3,t53972),(5,t53973),(7,t53974),(9,t53975)])
theorem t28740_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,8,0,2,0,3] [] [] t28740 = true := by
  dsimp only [t28740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53971_ok,t53972_ok,t53973_ok,t53974_ok,t53975_ok]
  decide +kernel
def t28739 : CertTree := (.conflictDup 1 3 4 6)
theorem t28739_ok : checkTreeNode 12 85 9 [1,5,7,0,4,8,0,0,2,0,3] [] [] t28739 = true := by
  decide +kernel
def t28738 : CertTree := (.conflictDup 1 3 3 5)
theorem t28738_ok : checkTreeNode 12 85 9 [1,5,7,8,4,0,0,0,2,0,3] [] [] t28738 = true := by
  decide +kernel
def t28737 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28737_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,0,2,0,3] [8] [] t28737 = true := by
  decide +kernel
def t28736 : CertTree := (.branch false t53966 [(2,t53967),(4,t53968),(7,t53969),(9,t53970)])
theorem t28736_ok : checkTreeNode 12 85 9 [1,7,0,4,0,6,5,0,2,0,3] [] [] t28736 = true := by
  dsimp only [t28736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53966_ok,t53967_ok,t53968_ok,t53969_ok,t53970_ok]
  decide +kernel
def t28735 : CertTree := (.branch false t53961 [(2,t53962),(4,t53963),(5,t53964),(7,t53965)])
theorem t28735_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,5,0,2,8,3] [] [] t28735 = true := by
  dsimp only [t28735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53961_ok,t53962_ok,t53963_ok,t53964_ok,t53965_ok]
  decide +kernel
def t28734 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28734_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,5,8,2,0,3] [] [] t28734 = true := by
  decide +kernel
def t28733 : CertTree := (.branch false t53956 [(2,t53957),(4,t53958),(7,t53959),(9,t53960)])
theorem t28733_ok : checkTreeNode 12 85 9 [1,6,0,4,0,8,5,0,2,0,3] [] [] t28733 = true := by
  dsimp only [t28733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53956_ok,t53957_ok,t53958_ok,t53959_ok,t53960_ok]
  decide +kernel
def t28732 : CertTree := (.branch false t53951 [(2,t53952),(5,t53953),(7,t53954),(9,t53955)])
theorem t28732_ok : checkTreeNode 12 85 9 [1,6,0,4,8,0,5,0,2,0,3] [] [] t28732 = true := by
  dsimp only [t28732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53951_ok,t53952_ok,t53953_ok,t53954_ok,t53955_ok]
  decide +kernel
def t28731 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28731_ok : checkTreeNode 12 85 9 [1,6,8,4,0,0,5,0,2,0,3] [] [] t28731 = true := by
  decide +kernel
def t28730 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28730_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,5,0,2,0,3] [8] [] t28730 = true := by
  decide +kernel
def t14500 : CertTree := (.branch false t28767 [(2,t28768),(3,t28769),(5,t28770),(6,t28771),(7,t28772)])
theorem t14500_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,0,2,7,3] [] [] t14500 = true := by
  dsimp only [t14500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28767_ok,t28768_ok,t28769_ok,t28770_ok,t28771_ok,t28772_ok]
  decide +kernel
def t14499 : CertTree := (.branch false t28761 [(2,t28762),(3,t28763),(5,t28764),(6,t28765),(9,t28766)])
theorem t14499_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,7,2,0,3] [] [] t14499 = true := by
  dsimp only [t14499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28761_ok,t28762_ok,t28763_ok,t28764_ok,t28765_ok,t28766_ok]
  decide +kernel
def t14498 : CertTree := (.branch false t28755 [(2,t28756),(3,t28757),(5,t28758),(7,t28759),(9,t28760)])
theorem t14498_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,7,0,2,0,3] [] [] t14498 = true := by
  dsimp only [t14498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28755_ok,t28756_ok,t28757_ok,t28758_ok,t28759_ok,t28760_ok]
  decide +kernel
def t14497 : CertTree := (.branch false t28749 [(2,t28750),(3,t28751),(6,t28752),(7,t28753),(9,t28754)])
theorem t14497_ok : checkTreeNode 12 85 8 [1,5,0,0,4,7,0,0,2,0,3] [] [] t14497 = true := by
  dsimp only [t14497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28749_ok,t28750_ok,t28751_ok,t28752_ok,t28753_ok,t28754_ok]
  decide +kernel
def t14496 : CertTree := (.branch false t28743 [(2,t28744),(5,t28745),(6,t28746),(7,t28747),(9,t28748)])
theorem t14496_ok : checkTreeNode 12 85 8 [1,5,0,7,4,0,0,0,2,0,3] [] [] t14496 = true := by
  dsimp only [t14496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28743_ok,t28744_ok,t28745_ok,t28746_ok,t28747_ok,t28748_ok]
  decide +kernel
def t14495 : CertTree := (.branch false t28737 [(3,t28738),(5,t28739),(6,t28740),(7,t28741),(9,t28742)])
theorem t14495_ok : checkTreeNode 12 85 8 [1,5,7,0,4,0,0,0,2,0,3] [] [] t14495 = true := by
  dsimp only [t14495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28737_ok,t28738_ok,t28739_ok,t28740_ok,t28741_ok,t28742_ok]
  decide +kernel
def t14494 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t14494_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,0,2,0,3] [7] [] t14494 = true := by
  decide +kernel
def t14493 : CertTree := (.dual 40 [(1,p 0x5cb41c5a0c4472907962882),(3,p 0x5ca41c4a0c3c72905922082),(4,p 0x529448a1082),(3,p 0x14a50a1082)] [])
theorem t14493_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,5,0,2,7,3] [] [] t14493 = true := by
  decide +kernel
def t14492 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t14492_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,5,7,2,0,3] [] [] t14492 = true := by
  decide +kernel
def t14491 : CertTree := (.conflictDup 3 5 5 7)
theorem t14491_ok : checkTreeNode 12 85 8 [1,0,0,4,7,6,5,0,2,0,3] [] [] t14491 = true := by
  decide +kernel
def t14490 : CertTree := (.conflictDup 2 4 5 7)
theorem t14490_ok : checkTreeNode 12 85 8 [1,0,7,4,0,6,5,0,2,0,3] [] [] t14490 = true := by
  decide +kernel
def t14489 : CertTree := (.advance 0 2 t28736)
theorem t14489_ok : checkTreeNode 12 85 8 [1,7,0,4,0,6,5,0,2,0,3] [] [] t14489 = true := by
  dsimp only [t14489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28736_ok]
  decide +kernel
def t14488 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t14488_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,5,0,2,0,3] [7] [] t14488 = true := by
  decide +kernel
def t14487 : CertTree := (.branch false t28730 [(2,t28731),(4,t28732),(5,t28733),(7,t28734),(9,t28735)])
theorem t14487_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,5,0,2,0,3] [] [] t14487 = true := by
  dsimp only [t14487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28730_ok,t28731_ok,t28732_ok,t28733_ok,t28734_ok,t28735_ok]
  decide +kernel
def t6743 : CertTree := (.branch false t14494 [(2,t14495),(3,t14496),(5,t14497),(6,t14498),(7,t14499),(9,t14500)])
theorem t6743_ok : checkTreeNode 12 85 7 [1,5,0,0,4,0,0,0,2,0,3] [] [] t6743 = true := by
  dsimp only [t6743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14494_ok,t14495_ok,t14496_ok,t14497_ok,t14498_ok,t14499_ok,t14500_ok]
  decide +kernel
def t6742 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t6742_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,0,2,6,3] [] [] t6742 = true := by
  decide +kernel
def t6741 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6741_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,6,2,0,3] [] [] t6741 = true := by
  decide +kernel
def t6740 : CertTree := (.branch false t14488 [(1,t14489),(2,t14490),(4,t14491),(7,t14492),(9,t14493)])
theorem t6740_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,5,0,2,0,3] [] [] t6740 = true := by
  dsimp only [t6740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14488_ok,t14489_ok,t14490_ok,t14491_ok,t14492_ok,t14493_ok]
  decide +kernel
def t6739 : CertTree := (.dual 10002 [(351,p 0x2e5a925cb41c99062873106962882),(526,p 0x2e5a925cb41c98e62873106962882),(176,p 0x2e5a9254941c78e62873105922082),(701,p 0x2e529218c60a1082)] [])
theorem t6739_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,5,0,2,0,3] [] [] t6739 = true := by
  decide +kernel
def t6738 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6738_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,5,0,2,0,3] [] [] t6738 = true := by
  decide +kernel
def t6737 : CertTree := (.advance 0 2 t14487)
theorem t6737_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,5,0,2,0,3] [] [] t6737 = true := by
  dsimp only [t6737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14487_ok]
  decide +kernel
def t6736 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6736_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,0,2,0,3] [6] [] t6736 = true := by
  decide +kernel
def t2540 : CertTree := (.advance 0 2 t6743)
theorem t2540_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,0,0,2,0,3] [] [] t2540 = true := by
  dsimp only [t2540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6743_ok]
  decide +kernel
def t2539 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t2539_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,0,2,0,3] [5] [] t2539 = true := by
  decide +kernel
def t2538 : CertTree := (.dual 2 [(1,p 0x133cf2c529048a1082)] [])
theorem t2538_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,0,2,5,3] [] [] t2538 = true := by
  decide +kernel
def t2537 : CertTree := (.dual 10003 [(476,p 0x5cb5245a905533c72905922082),(953,p 0x5cb5245a904d13c62905922082),(476,p 0x5a9434b14a40a1082)] [])
theorem t2537_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,5,2,0,3] [] [] t2537 = true := by
  decide +kernel
def t2536 : CertTree := (.branch false t6736 [(1,t6737),(2,t6738),(4,t6739),(5,t6740),(7,t6741),(9,t6742)])
theorem t2536_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,5,0,2,0,3] [] [] t2536 = true := by
  dsimp only [t2536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6736_ok,t6737_ok,t6738_ok,t6739_ok,t6740_ok,t6741_ok,t6742_ok]
  decide +kernel
end Pure12L85
