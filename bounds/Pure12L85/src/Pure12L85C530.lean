import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190115 : CertTree := (.conflictDup 4 7 7 10)
theorem t190115_ok : checkTreeNode 12 85 14 [1,3,0,5,11,6,8,13,10,2,7] [] [] t190115 = true := by
  decide +kernel
def t190114 : CertTree := (.conflictDup 0 3 4 6)
theorem t190114_ok : checkTreeNode 12 85 14 [1,3,13,5,11,6,8,0,10,2,7] [] [] t190114 = true := by
  decide +kernel
def t190113 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190113_ok : checkTreeNode 12 85 14 [1,3,0,5,11,6,8,0,10,2,7] [13] [] t190113 = true := by
  decide +kernel
def t164171 : CertTree := (.conflictDup 4 6 7 9)
theorem t164171_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,11,6,12,2,7] [] [] t164171 = true := by
  decide +kernel
def t164170 : CertTree := (.conflictDup 2 4 6 8)
theorem t164170_ok : checkTreeNode 12 85 13 [1,3,12,5,10,8,11,6,0,2,7] [] [] t164170 = true := by
  decide +kernel
def t164169 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164169_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,11,6,0,2,7] [12] [] t164169 = true := by
  decide +kernel
def t164168 : CertTree := (.conflictDup 3 6 7 9)
theorem t164168_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,12,11,2,7] [] [] t164168 = true := by
  decide +kernel
def t164167 : CertTree := (.conflictDup 1 4 8 11)
theorem t164167_ok : checkTreeNode 12 85 13 [1,3,12,5,10,8,6,0,11,2,7] [] [] t164167 = true := by
  decide +kernel
def t164166 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164166_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,0,11,2,7] [12] [] t164166 = true := by
  decide +kernel
def t164165 : CertTree := (.conflictDup 5 7 8 10)
theorem t164165_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,11,12,2,7] [] [] t164165 = true := by
  decide +kernel
def t164164 : CertTree := (.conflictDup 2 4 6 8)
theorem t164164_ok : checkTreeNode 12 85 13 [1,3,12,5,10,8,6,11,0,2,7] [] [] t164164 = true := by
  decide +kernel
def t164163 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164163_ok : checkTreeNode 12 85 13 [1,3,0,5,10,8,6,11,0,2,7] [12] [] t164163 = true := by
  decide +kernel
def t164162 : CertTree := (.conflictDup 3 6 8 11)
theorem t164162_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,11,8,12,2,7] [] [] t164162 = true := by
  decide +kernel
def t164161 : CertTree := (.conflictDup 2 4 5 7)
theorem t164161_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,11,8,0,2,7] [] [] t164161 = true := by
  decide +kernel
def t164160 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164160_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,11,8,0,2,7] [12] [] t164160 = true := by
  decide +kernel
def t164159 : CertTree := (.branch false t190113 [(2,t190114),(7,t190115)])
theorem t164159_ok : checkTreeNode 12 85 13 [1,3,0,5,11,6,8,0,10,2,7] [] [] t164159 = true := by
  dsimp only [t164159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190113_ok,t190114_ok,t190115_ok]
  decide +kernel
def t164158 : CertTree := (.conflictDup 5 7 8 10)
theorem t164158_ok : checkTreeNode 12 85 13 [1,3,0,5,11,6,8,10,12,2,7] [] [] t164158 = true := by
  decide +kernel
def t164157 : CertTree := (.conflictDup 2 4 4 6)
theorem t164157_ok : checkTreeNode 12 85 13 [1,3,12,5,11,6,8,10,0,2,7] [] [] t164157 = true := by
  decide +kernel
def t164156 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164156_ok : checkTreeNode 12 85 13 [1,3,0,5,11,6,8,10,0,2,7] [12] [] t164156 = true := by
  decide +kernel
def t164155 : CertTree := (.conflictDup 6 8 8 11)
theorem t164155_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,12,11,2,7] [] [] t164155 = true := by
  decide +kernel
def t164154 : CertTree := (.conflictDup 1 4 8 11)
theorem t164154_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,8,0,11,2,7] [] [] t164154 = true := by
  decide +kernel
def t164153 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164153_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,0,11,2,7] [12] [] t164153 = true := by
  decide +kernel
def t164152 : CertTree := (.conflictDup 3 6 8 11)
theorem t164152_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,11,12,2,7] [] [] t164152 = true := by
  decide +kernel
def t164151 : CertTree := (.conflictDup 0 3 4 6)
theorem t164151_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,8,11,0,2,7] [] [] t164151 = true := by
  decide +kernel
def t164150 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164150_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,11,0,2,7] [12] [] t164150 = true := by
  decide +kernel
def t126777 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t126777_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,10,6,11,2,7] [] [] t126777 = true := by
  decide +kernel
def t126776 : CertTree := (.conflictDup 3 5 6 8)
theorem t126776_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,10,6,0,2,7] [] [] t126776 = true := by
  decide +kernel
def t126775 : CertTree := (.conflictDup 2 4 6 8)
theorem t126775_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,10,6,0,2,7] [] [] t126775 = true := by
  decide +kernel
def t126774 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126774_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,10,6,0,2,7] [11] [] t126774 = true := by
  decide +kernel
def t126773 : CertTree := (.dual 10002 [(833,p 0x54839839ca24418820c2),(834,p 0x44839839ca24418820c2)] [])
theorem t126773_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,0,6,11,2,7] [] [] t126773 = true := by
  decide +kernel
def t126772 : CertTree := (.branch false t164169 [(2,t164170),(8,t164171)])
theorem t126772_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,11,6,0,2,7] [] [] t126772 = true := by
  dsimp only [t126772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164169_ok,t164170_ok,t164171_ok]
  decide +kernel
def t126771 : CertTree := (.conflictDup 0 3 3 5)
theorem t126771_ok : checkTreeNode 12 85 12 [1,3,11,5,10,8,0,6,0,2,7] [] [] t126771 = true := by
  decide +kernel
def t126770 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126770_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,0,6,0,2,7] [11] [] t126770 = true := by
  decide +kernel
def t126769 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t126769_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,6,8,11,2,7] [] [] t126769 = true := by
  decide +kernel
def t126768 : CertTree := (.conflictDup 3 5 5 7)
theorem t126768_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,6,8,0,2,7] [] [] t126768 = true := by
  decide +kernel
def t126767 : CertTree := (.conflictDup 1 3 6 8)
theorem t126767_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,6,8,0,2,7] [] [] t126767 = true := by
  decide +kernel
def t126766 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126766_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,6,8,0,2,7] [11] [] t126766 = true := by
  decide +kernel
def t126765 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t126765_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,11,10,2,7] [] [] t126765 = true := by
  decide +kernel
def t126764 : CertTree := (.conflictDup 4 6 8 11)
theorem t126764_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,6,0,10,2,7] [] [] t126764 = true := by
  decide +kernel
def t126763 : CertTree := (.conflictDup 1 4 8 11)
theorem t126763_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,6,0,10,2,7] [] [] t126763 = true := by
  decide +kernel
def t126762 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126762_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,0,10,2,7] [11] [] t126762 = true := by
  decide +kernel
def t126761 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t126761_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,10,11,2,7] [] [] t126761 = true := by
  decide +kernel
def t126760 : CertTree := (.conflictDup 3 5 6 8)
theorem t126760_ok : checkTreeNode 12 85 12 [1,3,0,5,11,8,6,10,0,2,7] [] [] t126760 = true := by
  decide +kernel
def t126759 : CertTree := (.conflictDup 2 4 6 8)
theorem t126759_ok : checkTreeNode 12 85 12 [1,3,11,5,0,8,6,10,0,2,7] [] [] t126759 = true := by
  decide +kernel
def t126758 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126758_ok : checkTreeNode 12 85 12 [1,3,0,5,0,8,6,10,0,2,7] [11] [] t126758 = true := by
  decide +kernel
def t126757 : CertTree := (.branch false t164166 [(2,t164167),(7,t164168)])
theorem t126757_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,6,0,11,2,7] [] [] t126757 = true := by
  dsimp only [t126757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164166_ok,t164167_ok,t164168_ok]
  decide +kernel
def t126756 : CertTree := (.branch false t164163 [(2,t164164),(8,t164165)])
theorem t126756_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,6,11,0,2,7] [] [] t126756 = true := by
  dsimp only [t126756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164163_ok,t164164_ok,t164165_ok]
  decide +kernel
def t126755 : CertTree := (.conflictDup 1 3 5 7)
theorem t126755_ok : checkTreeNode 12 85 12 [1,3,11,5,10,8,6,0,0,2,7] [] [] t126755 = true := by
  decide +kernel
def t126754 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126754_ok : checkTreeNode 12 85 12 [1,3,0,5,10,8,6,0,0,2,7] [11] [] t126754 = true := by
  decide +kernel
def t126753 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t126753_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,10,8,11,2,7] [] [] t126753 = true := by
  decide +kernel
def t126752 : CertTree := (.conflictDup 3 5 5 7)
theorem t126752_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,10,8,0,2,7] [] [] t126752 = true := by
  decide +kernel
def t126751 : CertTree := (.conflictDup 2 4 5 7)
theorem t126751_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,10,8,0,2,7] [] [] t126751 = true := by
  decide +kernel
def t126750 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126750_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,10,8,0,2,7] [11] [] t126750 = true := by
  decide +kernel
def t126749 : CertTree := (.conflictDup 3 6 7 10)
theorem t126749_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,0,8,11,2,7] [] [] t126749 = true := by
  decide +kernel
def t126748 : CertTree := (.branch false t164160 [(2,t164161),(8,t164162)])
theorem t126748_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,11,8,0,2,7] [] [] t126748 = true := by
  dsimp only [t126748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164160_ok,t164161_ok,t164162_ok]
  decide +kernel
def t126747 : CertTree := (.conflictDup 2 4 4 6)
theorem t126747_ok : checkTreeNode 12 85 12 [1,3,11,5,10,6,0,8,0,2,7] [] [] t126747 = true := by
  decide +kernel
def t126746 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126746_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,0,8,0,2,7] [11] [] t126746 = true := by
  decide +kernel
def t126745 : CertTree := (.conflictDup 6 8 8 11)
theorem t126745_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,11,10,2,7] [] [] t126745 = true := by
  decide +kernel
def t126744 : CertTree := (.advance 8 10 t164159)
theorem t126744_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,8,0,10,2,7] [] [] t126744 = true := by
  dsimp only [t126744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164159_ok]
  decide +kernel
def t126743 : CertTree := (.conflictDup 1 4 8 11)
theorem t126743_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,8,0,10,2,7] [] [] t126743 = true := by
  decide +kernel
def t126742 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126742_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,0,10,2,7] [11] [] t126742 = true := by
  decide +kernel
def t126741 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t126741_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,10,11,2,7] [] [] t126741 = true := by
  decide +kernel
def t126740 : CertTree := (.branch false t164156 [(2,t164157),(8,t164158)])
theorem t126740_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,8,10,0,2,7] [] [] t126740 = true := by
  dsimp only [t126740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164156_ok,t164157_ok,t164158_ok]
  decide +kernel
def t126739 : CertTree := (.conflictDup 1 3 5 7)
theorem t126739_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,8,10,0,2,7] [] [] t126739 = true := by
  decide +kernel
def t126738 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126738_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,10,0,2,7] [11] [] t126738 = true := by
  decide +kernel
def t126737 : CertTree := (.branch false t164153 [(2,t164154),(7,t164155)])
theorem t126737_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,8,0,11,2,7] [] [] t126737 = true := by
  dsimp only [t126737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164153_ok,t164154_ok,t164155_ok]
  decide +kernel
def t126736 : CertTree := (.branch false t164150 [(2,t164151),(8,t164152)])
theorem t126736_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,8,11,0,2,7] [] [] t126736 = true := by
  dsimp only [t126736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164150_ok,t164151_ok,t164152_ok]
  decide +kernel
def t126735 : CertTree := (.conflictDup 1 3 5 7)
theorem t126735_ok : checkTreeNode 12 85 12 [1,3,11,5,10,6,8,0,0,2,7] [] [] t126735 = true := by
  decide +kernel
def t126734 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126734_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,8,0,0,2,7] [11] [] t126734 = true := by
  decide +kernel
def t126733 : CertTree := (.conflictDup 3 5 8 10)
theorem t126733_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,0,10,11,2,7] [] [] t126733 = true := by
  decide +kernel
def t126732 : CertTree := (.dual 9997 [(833,p 0xb96940b49c524c34618830c2),(417,p 0x5252)] [])
theorem t126732_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,11,10,0,2,7] [] [] t126732 = true := by
  decide +kernel
def t126731 : CertTree := (.conflictDup 1 3 4 6)
theorem t126731_ok : checkTreeNode 12 85 12 [1,3,11,5,8,6,0,10,0,2,7] [] [] t126731 = true := by
  decide +kernel
def t126730 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126730_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,0,10,0,2,7] [11] [] t126730 = true := by
  decide +kernel
def t126729 : CertTree := (.conflictDup 3 5 8 10)
theorem t126729_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,10,0,11,2,7] [] [] t126729 = true := by
  decide +kernel
def t126728 : CertTree := (.dual 9997 [(833,p 0xb96940b49c524c34618830c2),(417,p 0x5252)] [])
theorem t126728_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,10,11,0,2,7] [] [] t126728 = true := by
  decide +kernel
def t126727 : CertTree := (.conflictDup 2 4 5 7)
theorem t126727_ok : checkTreeNode 12 85 12 [1,3,11,5,8,6,10,0,0,2,7] [] [] t126727 = true := by
  decide +kernel
def t126726 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126726_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,10,0,0,2,7] [11] [] t126726 = true := by
  decide +kernel
def t89971 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89971_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,6,10,2,7] [] [] t89971 = true := by
  decide +kernel
def t89970 : CertTree := (.branch false t126774 [(2,t126775),(4,t126776),(8,t126777)])
theorem t89970_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,10,6,0,2,7] [] [] t89970 = true := by
  dsimp only [t89970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126774_ok,t126775_ok,t126776_ok,t126777_ok]
  decide +kernel
def t89969 : CertTree := (.branch false t126770 [(2,t126771),(6,t126772),(8,t126773)])
theorem t89969_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,0,6,0,2,7] [] [] t89969 = true := by
  dsimp only [t89969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126770_ok,t126771_ok,t126772_ok,t126773_ok]
  decide +kernel
def t89968 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t89968_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,0,6,0,2,7] [] [] t89968 = true := by
  decide +kernel
def t89967 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89967_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,0,6,0,2,7] [10] [] t89967 = true := by
  decide +kernel
def t89966 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t89966_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,8,10,2,7] [] [] t89966 = true := by
  decide +kernel
def t89965 : CertTree := (.branch false t126766 [(2,t126767),(4,t126768),(8,t126769)])
theorem t89965_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,6,8,0,2,7] [] [] t89965 = true := by
  dsimp only [t89965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126766_ok,t126767_ok,t126768_ok,t126769_ok]
  decide +kernel
def t89964 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t89964_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,6,8,0,2,7] [] [] t89964 = true := by
  decide +kernel
def t89963 : CertTree := (.conflictDup 0 3 6 8)
theorem t89963_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,6,8,0,2,7] [] [] t89963 = true := by
  decide +kernel
def t89962 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t89962_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,6,8,0,2,7] [10] [] t89962 = true := by
  decide +kernel
def t89961 : CertTree := (.branch false t126762 [(2,t126763),(4,t126764),(7,t126765)])
theorem t89961_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,0,10,2,7] [] [] t89961 = true := by
  dsimp only [t89961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126762_ok,t126763_ok,t126764_ok,t126765_ok]
  decide +kernel
def t89960 : CertTree := (.branch false t126758 [(2,t126759),(4,t126760),(8,t126761)])
theorem t89960_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,10,0,2,7] [] [] t89960 = true := by
  dsimp only [t89960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126758_ok,t126759_ok,t126760_ok,t126761_ok]
  decide +kernel
def t89959 : CertTree := (.branch false t126754 [(2,t126755),(7,t126756),(8,t126757)])
theorem t89959_ok : checkTreeNode 12 85 11 [1,3,0,5,10,8,6,0,0,2,7] [] [] t89959 = true := by
  dsimp only [t89959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126754_ok,t126755_ok,t126756_ok,t126757_ok]
  decide +kernel
def t89958 : CertTree := (.conflictDup 0 3 5 7)
theorem t89958_ok : checkTreeNode 12 85 11 [1,3,10,5,0,8,6,0,0,2,7] [] [] t89958 = true := by
  decide +kernel
def t89957 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89957_ok : checkTreeNode 12 85 11 [1,3,0,5,0,8,6,0,0,2,7] [10] [] t89957 = true := by
  decide +kernel
def t89956 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t89956_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,8,10,2,7] [] [] t89956 = true := by
  decide +kernel
def t89955 : CertTree := (.branch false t126750 [(2,t126751),(4,t126752),(8,t126753)])
theorem t89955_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,10,8,0,2,7] [] [] t89955 = true := by
  dsimp only [t89955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126750_ok,t126751_ok,t126752_ok,t126753_ok]
  decide +kernel
def t89954 : CertTree := (.branch false t126746 [(2,t126747),(6,t126748),(8,t126749)])
theorem t89954_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,0,8,0,2,7] [] [] t89954 = true := by
  dsimp only [t89954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126746_ok,t126747_ok,t126748_ok,t126749_ok]
  decide +kernel
def t89953 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t89953_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,0,8,0,2,7] [] [] t89953 = true := by
  decide +kernel
def t89952 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89952_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,8,0,2,7] [10] [] t89952 = true := by
  decide +kernel
def t89951 : CertTree := (.branch false t126742 [(2,t126743),(4,t126744),(7,t126745)])
theorem t89951_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,0,10,2,7] [] [] t89951 = true := by
  dsimp only [t89951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126742_ok,t126743_ok,t126744_ok,t126745_ok]
  decide +kernel
def t89950 : CertTree := (.branch false t126738 [(2,t126739),(4,t126740),(8,t126741)])
theorem t89950_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,10,0,2,7] [] [] t89950 = true := by
  dsimp only [t89950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126738_ok,t126739_ok,t126740_ok,t126741_ok]
  decide +kernel
def t89949 : CertTree := (.branch false t126734 [(2,t126735),(7,t126736),(8,t126737)])
theorem t89949_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,8,0,0,2,7] [] [] t89949 = true := by
  dsimp only [t89949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126734_ok,t126735_ok,t126736_ok,t126737_ok]
  decide +kernel
def t89948 : CertTree := (.conflictDup 0 3 5 7)
theorem t89948_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,8,0,0,2,7] [] [] t89948 = true := by
  decide +kernel
def t89947 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89947_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,0,0,2,7] [10] [] t89947 = true := by
  decide +kernel
def t89946 : CertTree := (.conflictDup 3 6 8 11)
theorem t89946_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,0,10,2,7] [] [] t89946 = true := by
  decide +kernel
def t89945 : CertTree := (.branch false t126730 [(2,t126731),(6,t126732),(8,t126733)])
theorem t89945_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,10,0,2,7] [] [] t89945 = true := by
  dsimp only [t89945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126730_ok,t126731_ok,t126732_ok,t126733_ok]
  decide +kernel
def t89944 : CertTree := (.branch false t126726 [(2,t126727),(7,t126728),(8,t126729)])
theorem t89944_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,10,0,0,2,7] [] [] t89944 = true := by
  dsimp only [t89944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126726_ok,t126727_ok,t126728_ok,t126729_ok]
  decide +kernel
def t89943 : CertTree := (.conflictDup 0 3 4 6)
theorem t89943_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,0,0,0,2,7] [] [] t89943 = true := by
  decide +kernel
def t89942 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t89942_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,0,0,2,7] [10] [] t89942 = true := by
  decide +kernel
def t54252 : CertTree := (.branch false t89967 [(2,t89968),(4,t89969),(6,t89970),(8,t89971)])
theorem t54252_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,0,6,0,2,7] [] [] t54252 = true := by
  dsimp only [t54252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89967_ok,t89968_ok,t89969_ok,t89970_ok,t89971_ok]
  decide +kernel
def t54251 : CertTree := (.branch false t89962 [(2,t89963),(4,t89964),(5,t89965),(8,t89966)])
theorem t54251_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,6,8,0,2,7] [] [] t54251 = true := by
  dsimp only [t54251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89962_ok,t89963_ok,t89964_ok,t89965_ok,t89966_ok]
  decide +kernel
def t54250 : CertTree := (.branch false t89957 [(2,t89958),(4,t89959),(7,t89960),(8,t89961)])
theorem t54250_ok : checkTreeNode 12 85 10 [1,3,0,5,0,8,6,0,0,2,7] [] [] t54250 = true := by
  dsimp only [t54250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89957_ok,t89958_ok,t89959_ok,t89960_ok,t89961_ok]
  decide +kernel
def t54249 : CertTree := (.branch false t89952 [(2,t89953),(4,t89954),(6,t89955),(8,t89956)])
theorem t54249_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,8,0,2,7] [] [] t54249 = true := by
  dsimp only [t54249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89952_ok,t89953_ok,t89954_ok,t89955_ok,t89956_ok]
  decide +kernel
def t54248 : CertTree := (.branch false t89947 [(2,t89948),(4,t89949),(7,t89950),(8,t89951)])
theorem t54248_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,0,0,2,7] [] [] t54248 = true := by
  dsimp only [t54248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89947_ok,t89948_ok,t89949_ok,t89950_ok,t89951_ok]
  decide +kernel
def t54247 : CertTree := (.branch false t89942 [(2,t89943),(6,t89944),(7,t89945),(8,t89946)])
theorem t54247_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,0,0,2,7] [] [] t54247 = true := by
  dsimp only [t54247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89942_ok,t89943_ok,t89944_ok,t89945_ok,t89946_ok]
  decide +kernel
def t28918 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t28918_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,6,8,2,7] [] [] t28918 = true := by
  decide +kernel
def t28917 : CertTree := (.dual 16 [(1,p 0xb96940a49c8a239482c518828c2),(1,p 0xb96940a49c89e31482c418820c2),(2,p 0x318c)] [])
theorem t28917_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,8,6,0,2,7] [] [] t28917 = true := by
  decide +kernel
def t28916 : CertTree := (.advance 9 11 t54252)
theorem t28916_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,0,6,0,2,7] [] [] t28916 = true := by
  dsimp only [t28916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54252_ok]
  decide +kernel
def t28915 : CertTree := (.dual 16 [(1,p 0xb96941544831439882c518828c2),(1,p 0xb96941544731431882c418820c2),(2,p 0x318c)] [])
theorem t28915_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,0,6,0,2,7] [] [] t28915 = true := by
  decide +kernel
def t28914 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t28914_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,0,6,0,2,7] [] [] t28914 = true := by
  decide +kernel
def t28913 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t28913_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,6,0,2,7] [8] [] t28913 = true := by
  decide +kernel
def t28912 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t28912_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,0,8,2,7] [] [] t28912 = true := by
  decide +kernel
def t28911 : CertTree := (.advance 9 11 t54251)
theorem t28911_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,8,0,2,7] [] [] t28911 = true := by
  dsimp only [t28911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54251_ok]
  decide +kernel
def t28910 : CertTree := (.advance 9 11 t54250)
theorem t28910_ok : checkTreeNode 12 85 9 [1,3,0,5,0,8,6,0,0,2,7] [] [] t28910 = true := by
  dsimp only [t28910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54250_ok]
  decide +kernel
def t28909 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t28909_ok : checkTreeNode 12 85 9 [1,3,0,5,8,0,6,0,0,2,7] [] [] t28909 = true := by
  decide +kernel
def t28908 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t28908_ok : checkTreeNode 12 85 9 [1,3,8,5,0,0,6,0,0,2,7] [] [] t28908 = true := by
  decide +kernel
def t28907 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t28907_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,6,0,0,2,7] [8] [] t28907 = true := by
  decide +kernel
def t28906 : CertTree := (.dual 10002 [(833,p 0x5d120e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a),(834,p 0x39ce)] [])
theorem t28906_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,0,8,2,7] [] [] t28906 = true := by
  decide +kernel
def t28905 : CertTree := (.advance 9 11 t54249)
theorem t28905_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,8,0,2,7] [] [] t28905 = true := by
  dsimp only [t28905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54249_ok]
  decide +kernel
def t28904 : CertTree := (.advance 9 11 t54248)
theorem t28904_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,8,0,0,2,7] [] [] t28904 = true := by
  dsimp only [t28904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54248_ok]
  decide +kernel
def t28903 : CertTree := (.advance 9 11 t54247)
theorem t28903_ok : checkTreeNode 12 85 9 [1,3,0,5,8,6,0,0,0,2,7] [] [] t28903 = true := by
  dsimp only [t28903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54247_ok]
  decide +kernel
def t28902 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t28902_ok : checkTreeNode 12 85 9 [1,3,8,5,0,6,0,0,0,2,7] [] [] t28902 = true := by
  decide +kernel
def t28901 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t28901_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,0,0,2,7] [8] [] t28901 = true := by
  decide +kernel
def t14667 : CertTree := (.branch false t28913 [(2,t28914),(4,t28915),(5,t28916),(6,t28917),(8,t28918)])
theorem t14667_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,6,0,2,7] [] [] t14667 = true := by
  dsimp only [t14667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28913_ok,t28914_ok,t28915_ok,t28916_ok,t28917_ok,t28918_ok]
  decide +kernel
def t14666 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e9a2394834518828c2),(1,p 0x5cb5a85ad22d682689e31482c418820c2),(2,p 0x5cb5a85ad22d682289e314824418820c2),(3,p 0x2e5ad42d692279a29481c318818c2),(1,p 0x5cb5a879a294a),(15,p 0x5ad6)] [])
theorem t14666_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,6,7,2,0] [] [] t14666 = true := by
  decide +kernel
def t14665 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c8a231482c518828c2),(417,p 0x5cb5a8b96940a49c8a2314824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14665_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,7,6,0,2,0] [] [] t14665 = true := by
  decide +kernel
def t14664 : CertTree := (.dual 8 [(1,p 0x5cb5a8b96941520e61e39482c518820c2),(4,p 0x5ad6)] [])
theorem t14664_ok : checkTreeNode 12 85 8 [1,3,0,5,0,7,0,6,0,2,0] [] [] t14664 = true := by
  decide +kernel
def t14663 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941544831431882c518828c2),(417,p 0x5cb5a8b969415448314318824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14663_ok : checkTreeNode 12 85 8 [1,3,0,5,7,0,0,6,0,2,0] [] [] t14663 = true := by
  decide +kernel
def t14662 : CertTree := (.dual 48 [(2,p 0x5cb5a8b9694174d11ca40c51852882942),(1,p 0x172d6a2e5a504d13c62902946),(2,p 0xb96b5172d282289e3148),(3,p 0x2e5ad42d292279a2948),(1,p 0x5cb5a879a294a),(15,p 0x5ad6)] [])
theorem t14662_ok : checkTreeNode 12 85 8 [1,3,7,5,0,0,0,6,0,2,0] [] [] t14662 = true := by
  decide +kernel
def t14661 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e9a2394834518828c2),(1,p 0xb96b5172d282689e31482c418820c2),(2,p 0xb96b5172d282289e314824418820c2),(3,p 0x2e5ad42d292279a29481c318818c2),(1,p 0x5cb5a879a294a),(15,p 0x5ad6)] [])
theorem t14661_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,6,0,2,0] [7] [] t14661 = true := by
  decide +kernel
def t14660 : CertTree := (.branch false t28907 [(2,t28908),(4,t28909),(5,t28910),(7,t28911),(8,t28912)])
theorem t14660_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,0,0,2,7] [] [] t14660 = true := by
  dsimp only [t14660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28907_ok,t28908_ok,t28909_ok,t28910_ok,t28911_ok,t28912_ok]
  decide +kernel
def t14659 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t14659_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,0,7,2,0] [] [] t14659 = true := by
  decide +kernel
def t14658 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c8a231482c518828c2),(417,p 0x5cb5a8b96940a49c8a2314824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14658_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,7,0,2,0] [] [] t14658 = true := by
  decide +kernel
def t14657 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14657_ok : checkTreeNode 12 85 8 [1,3,0,5,0,7,6,0,0,2,0] [] [] t14657 = true := by
  decide +kernel
def t14656 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t14656_ok : checkTreeNode 12 85 8 [1,3,0,5,7,0,6,0,0,2,0] [] [] t14656 = true := by
  decide +kernel
def t14655 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4d11ca40c51852882942),(1,p 0x172d6a2eb9283913c62902946),(2,p 0xb96b5175c841c89e3148),(3,p 0xb96b51744841c79a2948),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t14655_ok : checkTreeNode 12 85 8 [1,3,7,5,0,0,6,0,0,2,0] [] [] t14655 = true := by
  decide +kernel
def t14654 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c9a2394834518828c2),(1,p 0xb96b5175c941c89e31482c418820c2),(2,p 0xb96b5175c841c89e314824418820c2),(3,p 0xb96b51744841c79a29481c318818c2),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t14654_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,0,0,2,0] [7] [] t14654 = true := by
  decide +kernel
def t14653 : CertTree := (.branch false t28901 [(2,t28902),(4,t28903),(6,t28904),(7,t28905),(8,t28906)])
theorem t14653_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,0,0,2,7] [] [] t14653 = true := by
  dsimp only [t14653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28901_ok,t28902_ok,t28903_ok,t28904_ok,t28905_ok,t28906_ok]
  decide +kernel
def t14652 : CertTree := (.dual 10002 [(1667,p 0x5cb5a85ad25d120e61e314824418820c2),(1666,p 0xb96b50739c294a)] [])
theorem t14652_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,0,7,2,0] [] [] t14652 = true := by
  decide +kernel
def t14651 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t14651_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,7,0,2,0] [] [] t14651 = true := by
  decide +kernel
def t14650 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14650_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,7,0,0,2,0] [] [] t14650 = true := by
  decide +kernel
def t14649 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14649_ok : checkTreeNode 12 85 8 [1,3,0,5,7,6,0,0,0,2,0] [] [] t14649 = true := by
  decide +kernel
def t14648 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14648_ok : checkTreeNode 12 85 8 [1,3,7,5,0,6,0,0,0,2,0] [] [] t14648 = true := by
  decide +kernel
def t14647 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14647_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,0,0,2,0] [7] [] t14647 = true := by
  decide +kernel
def t6843 : CertTree := (.dual 10001 [(127,p 0xb96b50b5a4baa89e39482c518828c2),(379,p 0xb96b50b5a4baa89e39482c418820c2),(127,p 0xb96b50b5a4baa79e39482c418820c2),(886,p 0xb96b50b5a4aa279a314824418820c2),(1519,p 0x172d6a2279a294a),(253,p 0x5cb5a879a294a),(380,p 0x172d6a1e318c),(253,p 0x5cb5a839ce)] [])
theorem t6843_ok : checkTreeNode 12 85 7 [1,3,0,5,0,0,0,0,6,2,0] [] [] t6843 = true := by
  decide +kernel
def t6842 : CertTree := (.branch false t14661 [(2,t14662),(4,t14663),(5,t14664),(6,t14665),(8,t14666),(10,t14667)])
theorem t6842_ok : checkTreeNode 12 85 7 [1,3,0,5,0,0,0,6,0,2,0] [] [] t6842 = true := by
  dsimp only [t6842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14661_ok,t14662_ok,t14663_ok,t14664_ok,t14665_ok,t14666_ok,t14667_ok]
  decide +kernel
def t6841 : CertTree := (.branch false t14654 [(2,t14655),(4,t14656),(5,t14657),(7,t14658),(8,t14659),(10,t14660)])
theorem t6841_ok : checkTreeNode 12 85 7 [1,3,0,5,0,0,6,0,0,2,0] [] [] t6841 = true := by
  dsimp only [t6841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14654_ok,t14655_ok,t14656_ok,t14657_ok,t14658_ok,t14659_ok,t14660_ok]
  decide +kernel
def t6840 : CertTree := (.branch false t14647 [(2,t14648),(4,t14649),(6,t14650),(7,t14651),(8,t14652),(10,t14653)])
theorem t6840_ok : checkTreeNode 12 85 7 [1,3,0,5,0,6,0,0,0,2,0] [] [] t6840 = true := by
  dsimp only [t6840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14647_ok,t14648_ok,t14649_ok,t14650_ok,t14651_ok,t14652_ok,t14653_ok]
  decide +kernel
end Pure12L85
