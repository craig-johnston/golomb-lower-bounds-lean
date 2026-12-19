import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t194984 : CertTree := (.conflictDup 4 7 7 9)
theorem t194984_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,6,13,7,8,2] [] [] t194984 = true := by
  decide +kernel
def t194983 : CertTree := (.conflictDup 1 3 8 11)
theorem t194983_ok : checkTreeNode 12 85 14 [1,4,13,12,11,3,6,0,7,8,2] [] [] t194983 = true := by
  decide +kernel
def t194982 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194982_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,6,0,7,8,2] [13] [] t194982 = true := by
  decide +kernel
def t194981 : CertTree := (.conflictDup 3 6 7 10)
theorem t194981_ok : checkTreeNode 12 85 14 [1,4,0,11,13,3,6,12,7,8,2] [] [] t194981 = true := by
  decide +kernel
def t194980 : CertTree := (.conflictDup 1 3 8 11)
theorem t194980_ok : checkTreeNode 12 85 14 [1,4,13,11,0,3,6,12,7,8,2] [] [] t194980 = true := by
  decide +kernel
def t194979 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194979_ok : checkTreeNode 12 85 14 [1,4,0,11,0,3,6,12,7,8,2] [13] [] t194979 = true := by
  decide +kernel
def t194978 : CertTree := (.conflictDup 4 7 8 10)
theorem t194978_ok : checkTreeNode 12 85 14 [1,4,0,7,12,3,6,11,13,8,2] [] [] t194978 = true := by
  decide +kernel
def t194977 : CertTree := (.conflictDup 1 3 6 8)
theorem t194977_ok : checkTreeNode 12 85 14 [1,4,13,7,12,3,6,11,0,8,2] [] [] t194977 = true := by
  decide +kernel
def t194976 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194976_ok : checkTreeNode 12 85 14 [1,4,0,7,12,3,6,11,0,8,2] [13] [] t194976 = true := by
  decide +kernel
def t194975 : CertTree := (.conflictDup 3 6 8 11)
theorem t194975_ok : checkTreeNode 12 85 14 [1,4,0,7,13,3,6,8,11,10,2] [] [] t194975 = true := by
  decide +kernel
def t194974 : CertTree := (.conflictDup 0 4 6 9)
theorem t194974_ok : checkTreeNode 12 85 14 [1,4,13,7,0,3,6,8,11,10,2] [] [] t194974 = true := by
  decide +kernel
def t194973 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194973_ok : checkTreeNode 12 85 14 [1,4,0,7,0,3,6,8,11,10,2] [13] [] t194973 = true := by
  decide +kernel
def t194972 : CertTree := (.conflictDup 0 4 8 10)
theorem t194972_ok : checkTreeNode 12 85 14 [1,4,11,7,0,3,6,8,13,10,2] [] [] t194972 = true := by
  decide +kernel
def t194971 : CertTree := (.conflictDup 1 4 4 7)
theorem t194971_ok : checkTreeNode 12 85 14 [1,4,11,7,13,3,6,8,0,10,2] [] [] t194971 = true := by
  decide +kernel
def t194970 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t194970_ok : checkTreeNode 12 85 14 [1,4,11,7,0,3,6,8,0,10,2] [13] [] t194970 = true := by
  decide +kernel
def t173761 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t173761_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,6,12,7,8,2] [] [] t173761 = true := by
  decide +kernel
def t173760 : CertTree := (.branch false t194982 [(2,t194983),(7,t194984)])
theorem t173760_ok : checkTreeNode 12 85 13 [1,4,0,12,11,3,6,0,7,8,2] [] [] t173760 = true := by
  dsimp only [t173760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194982_ok,t194983_ok,t194984_ok]
  decide +kernel
def t173759 : CertTree := (.conflictDup 0 3 8 11)
theorem t173759_ok : checkTreeNode 12 85 13 [1,4,12,0,11,3,6,0,7,8,2] [] [] t173759 = true := by
  decide +kernel
def t173758 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t173758_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,6,0,7,8,2] [12] [] t173758 = true := by
  decide +kernel
def t173757 : CertTree := (.branch false t194979 [(2,t194980),(4,t194981)])
theorem t173757_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,6,12,7,8,2] [] [] t173757 = true := by
  dsimp only [t173757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194979_ok,t194980_ok,t194981_ok]
  decide +kernel
def t173756 : CertTree := (.conflictDup 4 6 8 10)
theorem t173756_ok : checkTreeNode 12 85 13 [1,4,0,11,12,3,6,0,7,8,2] [] [] t173756 = true := by
  decide +kernel
def t173755 : CertTree := (.conflictDup 0 3 8 11)
theorem t173755_ok : checkTreeNode 12 85 13 [1,4,12,11,0,3,6,0,7,8,2] [] [] t173755 = true := by
  decide +kernel
def t173754 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173754_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,6,0,7,8,2] [12] [] t173754 = true := by
  decide +kernel
def t173753 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t173753_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,6,7,12,8,2] [] [] t173753 = true := by
  decide +kernel
def t173752 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t173752_ok : checkTreeNode 12 85 13 [1,4,0,11,12,3,6,7,0,8,2] [] [] t173752 = true := by
  decide +kernel
def t173751 : CertTree := (.conflictDup 1 3 5 8)
theorem t173751_ok : checkTreeNode 12 85 13 [1,4,12,11,0,3,6,7,0,8,2] [] [] t173751 = true := by
  decide +kernel
def t173750 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173750_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,6,7,0,8,2] [12] [] t173750 = true := by
  decide +kernel
def t173749 : CertTree := (.conflictDup 5 8 8 11)
theorem t173749_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,6,12,8,11,2] [] [] t173749 = true := by
  decide +kernel
def t173748 : CertTree := (.conflictDup 3 5 8 10)
theorem t173748_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,6,0,8,11,2] [] [] t173748 = true := by
  decide +kernel
def t173747 : CertTree := (.conflictDup 1 3 4 7)
theorem t173747_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,6,0,8,11,2] [] [] t173747 = true := by
  decide +kernel
def t173746 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t173746_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,6,0,8,11,2] [12] [] t173746 = true := by
  decide +kernel
def t173745 : CertTree := (.conflictDup 5 8 8 11)
theorem t173745_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,6,12,11,8,2] [] [] t173745 = true := by
  decide +kernel
def t173744 : CertTree := (.conflictDup 4 7 8 11)
theorem t173744_ok : checkTreeNode 12 85 13 [1,4,0,7,12,3,6,0,11,8,2] [] [] t173744 = true := by
  decide +kernel
def t173743 : CertTree := (.conflictDup 2 4 8 10)
theorem t173743_ok : checkTreeNode 12 85 13 [1,4,12,7,0,3,6,0,11,8,2] [] [] t173743 = true := by
  decide +kernel
def t173742 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173742_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,6,0,11,8,2] [12] [] t173742 = true := by
  decide +kernel
def t173741 : CertTree := (.conflictDup 5 8 8 10)
theorem t173741_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,6,11,12,8,2] [] [] t173741 = true := by
  decide +kernel
def t173740 : CertTree := (.branch false t194976 [(2,t194977),(8,t194978)])
theorem t173740_ok : checkTreeNode 12 85 13 [1,4,0,7,12,3,6,11,0,8,2] [] [] t173740 = true := by
  dsimp only [t173740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194976_ok,t194977_ok,t194978_ok]
  decide +kernel
def t173739 : CertTree := (.conflictDup 0 3 6 8)
theorem t173739_ok : checkTreeNode 12 85 13 [1,4,12,7,0,3,6,11,0,8,2] [] [] t173739 = true := by
  decide +kernel
def t173738 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173738_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,6,11,0,8,2] [12] [] t173738 = true := by
  decide +kernel
def t173737 : CertTree := (.conflictDup 4 7 8 10)
theorem t173737_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,6,0,12,8,2] [] [] t173737 = true := by
  decide +kernel
def t173736 : CertTree := (.conflictDup 3 5 6 8)
theorem t173736_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,6,12,0,8,2] [] [] t173736 = true := by
  decide +kernel
def t173735 : CertTree := (.dual 5 [(1,p 0x174c841c420c),(1,p 0x264210)] [])
theorem t173735_ok : checkTreeNode 12 85 13 [1,4,12,7,11,3,6,0,0,8,2] [] [] t173735 = true := by
  decide +kernel
def t173734 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173734_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,6,0,0,8,2] [12] [] t173734 = true := by
  decide +kernel
def t173733 : CertTree := (.conflictDup 1 4 8 11)
theorem t173733_ok : checkTreeNode 12 85 13 [1,4,11,7,0,3,6,0,12,8,2] [] [] t173733 = true := by
  decide +kernel
def t173732 : CertTree := (.conflictDup 2 4 6 8)
theorem t173732_ok : checkTreeNode 12 85 13 [1,4,11,7,0,3,6,12,0,8,2] [] [] t173732 = true := by
  decide +kernel
def t173731 : CertTree := (.conflictDup 1 3 4 6)
theorem t173731_ok : checkTreeNode 12 85 13 [1,4,11,7,12,3,6,0,0,8,2] [] [] t173731 = true := by
  decide +kernel
def t173730 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t173730_ok : checkTreeNode 12 85 13 [1,4,11,7,0,3,6,0,0,8,2] [12] [] t173730 = true := by
  decide +kernel
def t173729 : CertTree := (.branch false t194973 [(2,t194974),(4,t194975)])
theorem t173729_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,6,8,11,10,2] [] [] t173729 = true := by
  dsimp only [t173729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194973_ok,t194974_ok,t194975_ok]
  decide +kernel
def t173728 : CertTree := (.branch false t194970 [(4,t194971),(8,t194972)])
theorem t173728_ok : checkTreeNode 12 85 13 [1,4,11,7,0,3,6,8,0,10,2] [] [] t173728 = true := by
  dsimp only [t173728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194970_ok,t194971_ok,t194972_ok]
  decide +kernel
def t139643 : CertTree := (.conflictDup 6 8 8 11)
theorem t139643_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,6,11,7,8,2] [] [] t139643 = true := by
  decide +kernel
def t139642 : CertTree := (.branch false t173758 [(2,t173759),(3,t173760),(7,t173761)])
theorem t139642_ok : checkTreeNode 12 85 12 [1,4,0,0,11,3,6,0,7,8,2] [] [] t139642 = true := by
  dsimp only [t139642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173758_ok,t173759_ok,t173760_ok,t173761_ok]
  decide +kernel
def t139641 : CertTree := (.branch false t173754 [(2,t173755),(4,t173756),(7,t173757)])
theorem t139641_ok : checkTreeNode 12 85 12 [1,4,0,11,0,3,6,0,7,8,2] [] [] t139641 = true := by
  dsimp only [t139641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173754_ok,t173755_ok,t173756_ok,t173757_ok]
  decide +kernel
def t139640 : CertTree := (.conflictDup 1 3 8 10)
theorem t139640_ok : checkTreeNode 12 85 12 [1,4,11,0,0,3,6,0,7,8,2] [] [] t139640 = true := by
  decide +kernel
def t139639 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t139639_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,6,0,7,8,2] [11] [] t139639 = true := by
  decide +kernel
def t139638 : CertTree := (.conflictDup 6 8 8 10)
theorem t139638_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,6,11,7,10,2] [] [] t139638 = true := by
  decide +kernel
def t139637 : CertTree := (.conflictDup 3 5 8 11)
theorem t139637_ok : checkTreeNode 12 85 12 [1,4,0,8,11,3,6,0,7,10,2] [] [] t139637 = true := by
  decide +kernel
def t139636 : CertTree := (.conflictDup 2 4 8 11)
theorem t139636_ok : checkTreeNode 12 85 12 [1,4,11,8,0,3,6,0,7,10,2] [] [] t139636 = true := by
  decide +kernel
def t139635 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139635_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,6,0,7,10,2] [11] [] t139635 = true := by
  decide +kernel
def t139634 : CertTree := (.conflictDup 4 6 9 11)
theorem t139634_ok : checkTreeNode 12 85 12 [1,4,0,8,10,3,6,0,7,11,2] [] [] t139634 = true := by
  decide +kernel
def t139633 : CertTree := (.conflictDup 3 5 7 9)
theorem t139633_ok : checkTreeNode 12 85 12 [1,4,0,8,10,3,6,11,7,0,2] [] [] t139633 = true := by
  decide +kernel
def t139632 : CertTree := (.conflictDup 2 4 4 7)
theorem t139632_ok : checkTreeNode 12 85 12 [1,4,11,8,10,3,6,0,7,0,2] [] [] t139632 = true := by
  decide +kernel
def t139631 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139631_ok : checkTreeNode 12 85 12 [1,4,0,8,10,3,6,0,7,0,2] [11] [] t139631 = true := by
  decide +kernel
def t139630 : CertTree := (.conflictDup 2 4 8 10)
theorem t139630_ok : checkTreeNode 12 85 12 [1,4,10,8,0,3,6,0,7,11,2] [] [] t139630 = true := by
  decide +kernel
def t139629 : CertTree := (.conflictDup 2 4 7 9)
theorem t139629_ok : checkTreeNode 12 85 12 [1,4,10,8,0,3,6,11,7,0,2] [] [] t139629 = true := by
  decide +kernel
def t139628 : CertTree := (.conflictDup 1 3 4 6)
theorem t139628_ok : checkTreeNode 12 85 12 [1,4,10,8,11,3,6,0,7,0,2] [] [] t139628 = true := by
  decide +kernel
def t139627 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t139627_ok : checkTreeNode 12 85 12 [1,4,10,8,0,3,6,0,7,0,2] [11] [] t139627 = true := by
  decide +kernel
def t139626 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t139626_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,6,7,11,8,2] [] [] t139626 = true := by
  decide +kernel
def t139625 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t139625_ok : checkTreeNode 12 85 12 [1,4,0,0,11,3,6,7,0,8,2] [] [] t139625 = true := by
  decide +kernel
def t139624 : CertTree := (.branch false t173750 [(2,t173751),(4,t173752),(8,t173753)])
theorem t139624_ok : checkTreeNode 12 85 12 [1,4,0,11,0,3,6,7,0,8,2] [] [] t139624 = true := by
  dsimp only [t139624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173750_ok,t173751_ok,t173752_ok,t173753_ok]
  decide +kernel
def t139623 : CertTree := (.conflictDup 0 3 5 8)
theorem t139623_ok : checkTreeNode 12 85 12 [1,4,11,0,0,3,6,7,0,8,2] [] [] t139623 = true := by
  decide +kernel
def t139622 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t139622_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,6,7,0,8,2] [11] [] t139622 = true := by
  decide +kernel
def t139621 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t139621_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,6,7,11,10,2] [] [] t139621 = true := by
  decide +kernel
def t139620 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t139620_ok : checkTreeNode 12 85 12 [1,4,0,8,11,3,6,7,0,10,2] [] [] t139620 = true := by
  decide +kernel
def t139619 : CertTree := (.conflictDup 0 3 5 8)
theorem t139619_ok : checkTreeNode 12 85 12 [1,4,11,8,0,3,6,7,0,10,2] [] [] t139619 = true := by
  decide +kernel
def t139618 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139618_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,6,7,0,10,2] [11] [] t139618 = true := by
  decide +kernel
def t139617 : CertTree := (.branch false t173746 [(2,t173747),(3,t173748),(7,t173749)])
theorem t139617_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,6,0,8,11,2] [] [] t139617 = true := by
  dsimp only [t139617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173746_ok,t173747_ok,t173748_ok,t173749_ok]
  decide +kernel
def t139616 : CertTree := (.dual 10006 [(417,p 0xb96a48b5205a8e2d4616a2933c718838c2),(1250,p 0xb96a48b1c318818c2)] [])
theorem t139616_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,6,11,8,0,2] [] [] t139616 = true := by
  decide +kernel
def t139615 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t139615_ok : checkTreeNode 12 85 12 [1,4,0,11,7,3,6,0,8,0,2] [] [] t139615 = true := by
  decide +kernel
def t139614 : CertTree := (.conflictDup 0 3 4 7)
theorem t139614_ok : checkTreeNode 12 85 12 [1,4,11,0,7,3,6,0,8,0,2] [] [] t139614 = true := by
  decide +kernel
def t139613 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t139613_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,6,0,8,0,2] [11] [] t139613 = true := by
  decide +kernel
def t139612 : CertTree := (.branch false t173742 [(2,t173743),(4,t173744),(7,t173745)])
theorem t139612_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,6,0,11,8,2] [] [] t139612 = true := by
  dsimp only [t139612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173742_ok,t173743_ok,t173744_ok,t173745_ok]
  decide +kernel
def t139611 : CertTree := (.branch false t173738 [(2,t173739),(4,t173740),(8,t173741)])
theorem t139611_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,6,11,0,8,2] [] [] t139611 = true := by
  dsimp only [t139611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173738_ok,t173739_ok,t173740_ok,t173741_ok]
  decide +kernel
def t139610 : CertTree := (.branch false t173734 [(2,t173735),(7,t173736),(8,t173737)])
theorem t139610_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,6,0,0,8,2] [] [] t139610 = true := by
  dsimp only [t139610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173734_ok,t173735_ok,t173736_ok,t173737_ok]
  decide +kernel
def t139609 : CertTree := (.branch false t173730 [(4,t173731),(7,t173732),(8,t173733)])
theorem t139609_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,6,0,0,8,2] [] [] t139609 = true := by
  dsimp only [t139609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173730_ok,t173731_ok,t173732_ok,t173733_ok]
  decide +kernel
def t139608 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139608_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,6,0,0,8,2] [11] [] t139608 = true := by
  decide +kernel
def t139607 : CertTree := (.conflictDup 5 8 8 11)
theorem t139607_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,6,11,8,10,2] [] [] t139607 = true := by
  decide +kernel
def t139606 : CertTree := (.conflictDup 4 7 8 11)
theorem t139606_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,6,0,8,10,2] [] [] t139606 = true := by
  decide +kernel
def t139605 : CertTree := (.conflictDup 2 4 8 10)
theorem t139605_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,6,0,8,10,2] [] [] t139605 = true := by
  decide +kernel
def t139604 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139604_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,6,0,8,10,2] [11] [] t139604 = true := by
  decide +kernel
def t139603 : CertTree := (.conflictDup 4 6 9 11)
theorem t139603_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,6,0,8,11,2] [] [] t139603 = true := by
  decide +kernel
def t139602 : CertTree := (.conflictDup 4 7 7 9)
theorem t139602_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,6,11,8,0,2] [] [] t139602 = true := by
  decide +kernel
def t139601 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t139601_ok : checkTreeNode 12 85 12 [1,4,11,7,10,3,6,0,8,0,2] [] [] t139601 = true := by
  decide +kernel
def t139600 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t139600_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,6,0,8,0,2] [11] [] t139600 = true := by
  decide +kernel
def t139599 : CertTree := (.advance 9 11 t173729)
theorem t139599_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,6,8,11,10,2] [] [] t139599 = true := by
  dsimp only [t139599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173729_ok]
  decide +kernel
def t139598 : CertTree := (.conflictDup 4 6 6 8)
theorem t139598_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,6,8,0,10,2] [] [] t139598 = true := by
  decide +kernel
def t139597 : CertTree := (.advance 9 11 t173728)
theorem t139597_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,6,8,0,10,2] [] [] t139597 = true := by
  dsimp only [t139597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173728_ok]
  decide +kernel
def t139596 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139596_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,6,8,0,10,2] [11] [] t139596 = true := by
  decide +kernel
def t100875 : CertTree := (.branch false t139639 [(2,t139640),(3,t139641),(4,t139642),(7,t139643)])
theorem t100875_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,6,0,7,8,2] [] [] t100875 = true := by
  dsimp only [t100875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139639_ok,t139640_ok,t139641_ok,t139642_ok,t139643_ok]
  decide +kernel
def t100874 : CertTree := (.conflictDup 4 7 8 10)
theorem t100874_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,6,0,7,10,2] [] [] t100874 = true := by
  decide +kernel
def t100873 : CertTree := (.conflictDup 4 7 7 9)
theorem t100873_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,6,10,7,0,2] [] [] t100873 = true := by
  decide +kernel
def t100872 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(3333,p 0x5294)] [])
theorem t100872_ok : checkTreeNode 12 85 11 [1,4,0,10,8,3,6,0,7,0,2] [] [] t100872 = true := by
  decide +kernel
def t100871 : CertTree := (.dual 10007 [(429,p 0xb96a4972d0716830941488e41872083902),(285,p 0x5ca52499083884182108),(2429,p 0x16a5084202108)] [])
theorem t100871_ok : checkTreeNode 12 85 11 [1,4,10,0,8,3,6,0,7,0,2] [] [] t100871 = true := by
  decide +kernel
def t100870 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t100870_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,6,0,7,0,2] [10] [] t100870 = true := by
  decide +kernel
def t100869 : CertTree := (.branch false t139635 [(2,t139636),(4,t139637),(7,t139638)])
theorem t100869_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,6,0,7,10,2] [] [] t100869 = true := by
  dsimp only [t100869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139635_ok,t139636_ok,t139637_ok,t139638_ok]
  decide +kernel
def t100868 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t100868_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,6,10,7,0,2] [] [] t100868 = true := by
  decide +kernel
def t100867 : CertTree := (.branch false t139631 [(2,t139632),(7,t139633),(9,t139634)])
theorem t100867_ok : checkTreeNode 12 85 11 [1,4,0,8,10,3,6,0,7,0,2] [] [] t100867 = true := by
  dsimp only [t100867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139631_ok,t139632_ok,t139633_ok,t139634_ok]
  decide +kernel
def t100866 : CertTree := (.branch false t139627 [(4,t139628),(7,t139629),(9,t139630)])
theorem t100866_ok : checkTreeNode 12 85 11 [1,4,10,8,0,3,6,0,7,0,2] [] [] t100866 = true := by
  dsimp only [t100866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139627_ok,t139628_ok,t139629_ok,t139630_ok]
  decide +kernel
def t100865 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t100865_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,6,0,7,0,2] [10] [] t100865 = true := by
  decide +kernel
def t100864 : CertTree := (.conflictDup 1 3 9 11)
theorem t100864_ok : checkTreeNode 12 85 11 [1,4,8,0,0,3,6,0,7,10,2] [] [] t100864 = true := by
  decide +kernel
def t100863 : CertTree := (.dual 10003 [(313,p 0x2e5a922d482268841842082102),(937,p 0x2e5a922d481e68841842082102),(313,p 0x172d491e68841842082102),(625,p 0x2d4a1e2108)] [])
theorem t100863_ok : checkTreeNode 12 85 11 [1,4,8,0,0,3,6,10,7,0,2] [] [] t100863 = true := by
  decide +kernel
def t100862 : CertTree := (.conflictDup 0 3 4 6)
theorem t100862_ok : checkTreeNode 12 85 11 [1,4,8,0,10,3,6,0,7,0,2] [] [] t100862 = true := by
  decide +kernel
def t100861 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t100861_ok : checkTreeNode 12 85 11 [1,4,8,10,0,3,6,0,7,0,2] [] [] t100861 = true := by
  decide +kernel
def t100860 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t100860_ok : checkTreeNode 12 85 11 [1,4,8,0,0,3,6,0,7,0,2] [10] [] t100860 = true := by
  decide +kernel
def t100859 : CertTree := (.branch false t139622 [(2,t139623),(3,t139624),(4,t139625),(8,t139626)])
theorem t100859_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,6,7,0,8,2] [] [] t100859 = true := by
  dsimp only [t100859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139622_ok,t139623_ok,t139624_ok,t139625_ok,t139626_ok]
  decide +kernel
def t100858 : CertTree := (.branch false t139618 [(2,t139619),(4,t139620),(8,t139621)])
theorem t100858_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,6,7,0,10,2] [] [] t100858 = true := by
  dsimp only [t100858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139618_ok,t139619_ok,t139620_ok,t139621_ok]
  decide +kernel
def t100857 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t100857_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,6,7,10,0,2] [] [] t100857 = true := by
  decide +kernel
def t100856 : CertTree := (.conflictDup 4 6 6 8)
theorem t100856_ok : checkTreeNode 12 85 11 [1,4,0,8,10,3,6,7,0,0,2] [] [] t100856 = true := by
  decide +kernel
def t100855 : CertTree := (.dual 2 [(1,p 0x174c94a0314a)] [])
theorem t100855_ok : checkTreeNode 12 85 11 [1,4,10,8,0,3,6,7,0,0,2] [] [] t100855 = true := by
  decide +kernel
def t100854 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t100854_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,6,7,0,0,2] [10] [] t100854 = true := by
  decide +kernel
def t100853 : CertTree := (.branch false t139613 [(2,t139614),(3,t139615),(7,t139616),(9,t139617)])
theorem t100853_ok : checkTreeNode 12 85 11 [1,4,0,0,7,3,6,0,8,0,2] [] [] t100853 = true := by
  dsimp only [t100853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139613_ok,t139614_ok,t139615_ok,t139616_ok,t139617_ok]
  decide +kernel
def t100852 : CertTree := (.branch false t139608 [(2,t139609),(4,t139610),(7,t139611),(8,t139612)])
theorem t100852_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,6,0,0,8,2] [] [] t100852 = true := by
  dsimp only [t100852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139608_ok,t139609_ok,t139610_ok,t139611_ok,t139612_ok]
  decide +kernel
def t100851 : CertTree := (.branch false t139604 [(2,t139605),(4,t139606),(7,t139607)])
theorem t100851_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,6,0,8,10,2] [] [] t100851 = true := by
  dsimp only [t100851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139604_ok,t139605_ok,t139606_ok,t139607_ok]
  decide +kernel
def t100850 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t100850_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,6,10,8,0,2] [] [] t100850 = true := by
  decide +kernel
def t100849 : CertTree := (.branch false t139600 [(2,t139601),(7,t139602),(9,t139603)])
theorem t100849_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,6,0,8,0,2] [] [] t100849 = true := by
  dsimp only [t100849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139600_ok,t139601_ok,t139602_ok,t139603_ok]
  decide +kernel
def t100848 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t100848_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,6,0,8,0,2] [] [] t100848 = true := by
  decide +kernel
def t100847 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t100847_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,6,0,8,0,2] [10] [] t100847 = true := by
  decide +kernel
def t100846 : CertTree := (.branch false t139596 [(2,t139597),(4,t139598),(8,t139599)])
theorem t100846_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,6,8,0,10,2] [] [] t100846 = true := by
  dsimp only [t100846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139596_ok,t139597_ok,t139598_ok,t139599_ok]
  decide +kernel
def t100845 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t100845_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,6,8,10,0,2] [] [] t100845 = true := by
  decide +kernel
def t100844 : CertTree := (.conflictDup 3 5 5 8)
theorem t100844_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,6,8,0,0,2] [] [] t100844 = true := by
  decide +kernel
def t100843 : CertTree := (.conflictDup 1 3 6 8)
theorem t100843_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,6,8,0,0,2] [] [] t100843 = true := by
  decide +kernel
def t100842 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t100842_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,6,8,0,0,2] [10] [] t100842 = true := by
  decide +kernel
def t62924 : CertTree := (.advance 9 11 t100875)
theorem t62924_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,6,0,7,8,2] [] [] t62924 = true := by
  dsimp only [t62924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100875_ok]
  decide +kernel
def t62923 : CertTree := (.branch false t100870 [(2,t100871),(3,t100872),(7,t100873),(9,t100874)])
theorem t62923_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,6,0,7,0,2] [] [] t62923 = true := by
  dsimp only [t62923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100870_ok,t100871_ok,t100872_ok,t100873_ok,t100874_ok]
  decide +kernel
def t62922 : CertTree := (.branch false t100865 [(2,t100866),(4,t100867),(7,t100868),(9,t100869)])
theorem t62922_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,6,0,7,0,2] [] [] t62922 = true := by
  dsimp only [t62922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100865_ok,t100866_ok,t100867_ok,t100868_ok,t100869_ok]
  decide +kernel
def t62921 : CertTree := (.branch false t100860 [(3,t100861),(4,t100862),(7,t100863),(9,t100864)])
theorem t62921_ok : checkTreeNode 12 85 10 [1,4,8,0,0,3,6,0,7,0,2] [] [] t62921 = true := by
  dsimp only [t62921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100860_ok,t100861_ok,t100862_ok,t100863_ok,t100864_ok]
  decide +kernel
def t62920 : CertTree := (.advance 9 11 t100859)
theorem t62920_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,6,7,0,8,2] [] [] t62920 = true := by
  dsimp only [t62920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100859_ok]
  decide +kernel
def t62919 : CertTree := (.branch false t100854 [(2,t100855),(4,t100856),(8,t100857),(9,t100858)])
theorem t62919_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,6,7,0,0,2] [] [] t62919 = true := by
  dsimp only [t62919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100854_ok,t100855_ok,t100856_ok,t100857_ok,t100858_ok]
  decide +kernel
def t62918 : CertTree := (.advance 4 6 t100853)
theorem t62918_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,6,0,8,0,2] [] [] t62918 = true := by
  dsimp only [t62918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100853_ok]
  decide +kernel
def t62917 : CertTree := (.advance 9 11 t100852)
theorem t62917_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,6,0,0,8,2] [] [] t62917 = true := by
  dsimp only [t62917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100852_ok]
  decide +kernel
def t62916 : CertTree := (.branch false t100847 [(2,t100848),(4,t100849),(7,t100850),(9,t100851)])
theorem t62916_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,6,0,8,0,2] [] [] t62916 = true := by
  dsimp only [t62916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100847_ok,t100848_ok,t100849_ok,t100850_ok,t100851_ok]
  decide +kernel
def t62915 : CertTree := (.branch false t100842 [(2,t100843),(4,t100844),(8,t100845),(9,t100846)])
theorem t62915_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,6,8,0,0,2] [] [] t62915 = true := by
  dsimp only [t62915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100842_ok,t100843_ok,t100844_ok,t100845_ok,t100846_ok]
  decide +kernel
def t33586 : CertTree := (.advance 5 7 t62924)
theorem t33586_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,6,0,7,8,2] [] [] t33586 = true := by
  dsimp only [t33586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62924_ok]
  decide +kernel
def t33585 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t33585_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,6,8,7,0,2] [] [] t33585 = true := by
  decide +kernel
def t33584 : CertTree := (.advance 5 7 t62923)
theorem t33584_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,6,0,7,0,2] [] [] t33584 = true := by
  dsimp only [t33584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62923_ok]
  decide +kernel
def t33583 : CertTree := (.advance 5 7 t62922)
theorem t33583_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,6,0,7,0,2] [] [] t33583 = true := by
  dsimp only [t33583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62922_ok]
  decide +kernel
def t33582 : CertTree := (.advance 5 7 t62921)
theorem t33582_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,6,0,7,0,2] [] [] t33582 = true := by
  dsimp only [t33582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62921_ok]
  decide +kernel
def t33581 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t33581_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,6,0,7,0,2] [8] [] t33581 = true := by
  decide +kernel
def t33580 : CertTree := (.advance 5 7 t62920)
theorem t33580_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,6,7,0,8,2] [] [] t33580 = true := by
  dsimp only [t33580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62920_ok]
  decide +kernel
def t33579 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t33579_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,6,7,8,0,2] [] [] t33579 = true := by
  decide +kernel
def t33578 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33578_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,6,7,0,0,2] [] [] t33578 = true := by
  decide +kernel
def t33577 : CertTree := (.advance 5 7 t62919)
theorem t33577_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,6,7,0,0,2] [] [] t33577 = true := by
  dsimp only [t33577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62919_ok]
  decide +kernel
def t33576 : CertTree := (.conflictDup 0 3 6 8)
theorem t33576_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,6,7,0,0,2] [] [] t33576 = true := by
  decide +kernel
def t33575 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t33575_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,6,7,0,0,2] [8] [] t33575 = true := by
  decide +kernel
def t33574 : CertTree := (.conflictDup 4 6 9 11)
theorem t33574_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,6,0,0,8,2] [] [] t33574 = true := by
  decide +kernel
def t33573 : CertTree := (.advance 5 7 t62918)
theorem t33573_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,6,0,8,0,2] [] [] t33573 = true := by
  dsimp only [t33573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62918_ok]
  decide +kernel
def t33572 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33572_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,6,8,0,0,2] [] [] t33572 = true := by
  decide +kernel
def t33571 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t33571_ok : checkTreeNode 12 85 9 [1,4,0,8,7,3,6,0,0,0,2] [] [] t33571 = true := by
  decide +kernel
def t33570 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(1538,p 0x5d344841c2108),(1923,p 0x174c84202108)] [])
theorem t33570_ok : checkTreeNode 12 85 9 [1,4,8,0,7,3,6,0,0,0,2] [] [] t33570 = true := by
  decide +kernel
def t33569 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t33569_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,6,0,0,0,2] [8] [] t33569 = true := by
  decide +kernel
def t33568 : CertTree := (.advance 5 7 t62917)
theorem t33568_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,6,0,0,8,2] [] [] t33568 = true := by
  dsimp only [t33568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62917_ok]
  decide +kernel
def t33567 : CertTree := (.advance 5 7 t62916)
theorem t33567_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,6,0,8,0,2] [] [] t33567 = true := by
  dsimp only [t33567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62916_ok]
  decide +kernel
def t33566 : CertTree := (.advance 5 7 t62915)
theorem t33566_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,6,8,0,0,2] [] [] t33566 = true := by
  dsimp only [t33566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62915_ok]
  decide +kernel
def t33565 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t33565_ok : checkTreeNode 12 85 9 [1,4,0,7,8,3,6,0,0,0,2] [] [] t33565 = true := by
  decide +kernel
def t33564 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t33564_ok : checkTreeNode 12 85 9 [1,4,8,7,0,3,6,0,0,0,2] [] [] t33564 = true := by
  decide +kernel
def t33563 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t33563_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,6,0,0,0,2] [8] [] t33563 = true := by
  decide +kernel
def t16864 : CertTree := (.conflictDup 5 7 9 11)
theorem t16864_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,0,0,7,2] [] [] t16864 = true := by
  decide +kernel
def t16863 : CertTree := (.branch false t33581 [(2,t33582),(3,t33583),(4,t33584),(7,t33585),(9,t33586)])
theorem t16863_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,0,7,0,2] [] [] t16863 = true := by
  dsimp only [t16863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33581_ok,t33582_ok,t33583_ok,t33584_ok,t33585_ok,t33586_ok]
  decide +kernel
def t16862 : CertTree := (.branch false t33575 [(2,t33576),(3,t33577),(4,t33578),(8,t33579),(9,t33580)])
theorem t16862_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,7,0,0,2] [] [] t16862 = true := by
  dsimp only [t16862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33575_ok,t33576_ok,t33577_ok,t33578_ok,t33579_ok,t33580_ok]
  decide +kernel
def t16861 : CertTree := (.branch false t33569 [(2,t33570),(3,t33571),(7,t33572),(8,t33573),(9,t33574)])
theorem t16861_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,6,0,0,0,2] [] [] t16861 = true := by
  dsimp only [t16861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33569_ok,t33570_ok,t33571_ok,t33572_ok,t33573_ok,t33574_ok]
  decide +kernel
def t16860 : CertTree := (.branch false t33563 [(2,t33564),(4,t33565),(7,t33566),(8,t33567),(9,t33568)])
theorem t16860_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,6,0,0,0,2] [] [] t16860 = true := by
  dsimp only [t16860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33563_ok,t33564_ok,t33565_ok,t33566_ok,t33567_ok,t33568_ok]
  decide +kernel
def t16859 : CertTree := (.dual 10001 [(1667,p 0x2eba64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] [])
theorem t16859_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,6,0,0,0,2] [] [] t16859 = true := by
  decide +kernel
def t16858 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t16858_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,6,0,0,0,2] [7] [] t16858 = true := by
  decide +kernel
def t7823 : CertTree := (.branch false t16858 [(2,t16859),(3,t16860),(4,t16861),(7,t16862),(8,t16863),(9,t16864)])
theorem t7823_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,6,0,0,0,2] [] [] t7823 = true := by
  dsimp only [t7823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16858_ok,t16859_ok,t16860_ok,t16861_ok,t16862_ok,t16863_ok,t16864_ok]
  decide +kernel
end Pure12L85
