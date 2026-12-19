import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180111 : CertTree := (.conflictDup 4 6 6 8)
theorem t180111_ok : checkTreeNode 12 85 13 [2,1,0,5,10,8,6,12,9,7,4] [] [] t180111 = true := by
  decide +kernel
def t180110 : CertTree := (.conflictDup 0 4 8 11)
theorem t180110_ok : checkTreeNode 12 85 13 [2,1,12,5,10,8,6,0,9,7,4] [] [] t180110 = true := by
  decide +kernel
def t180109 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180109_ok : checkTreeNode 12 85 13 [2,1,0,5,10,8,6,0,9,7,4] [12] [] t180109 = true := by
  decide +kernel
def t180108 : CertTree := (.conflictDup 3 5 8 10)
theorem t180108_ok : checkTreeNode 12 85 13 [2,1,0,5,12,8,6,9,10,7,4] [] [] t180108 = true := by
  decide +kernel
def t180107 : CertTree := (.conflictDup 2 4 8 10)
theorem t180107_ok : checkTreeNode 12 85 13 [2,1,12,5,0,8,6,9,10,7,4] [] [] t180107 = true := by
  decide +kernel
def t180106 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180106_ok : checkTreeNode 12 85 13 [2,1,0,5,0,8,6,9,10,7,4] [12] [] t180106 = true := by
  decide +kernel
def t180105 : CertTree := (.conflictDup 4 7 8 11)
theorem t180105_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,6,10,12,7,4] [] [] t180105 = true := by
  decide +kernel
def t180104 : CertTree := (.conflictDup 2 5 5 8)
theorem t180104_ok : checkTreeNode 12 85 13 [2,1,12,5,8,9,6,10,0,7,4] [] [] t180104 = true := by
  decide +kernel
def t180103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180103_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,6,10,0,7,4] [12] [] t180103 = true := by
  decide +kernel
def t148347 : CertTree := (.branch false t180109 [(2,t180110),(7,t180111)])
theorem t148347_ok : checkTreeNode 12 85 12 [2,1,0,5,10,8,6,0,9,7,4] [] [] t148347 = true := by
  dsimp only [t148347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180109_ok,t180110_ok,t180111_ok]
  decide +kernel
def t148346 : CertTree := (.branch false t180106 [(2,t180107),(4,t180108)])
theorem t148346_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,6,9,10,7,4] [] [] t148346 = true := by
  dsimp only [t148346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180106_ok,t180107_ok,t180108_ok]
  decide +kernel
def t148345 : CertTree := (.branch false t180103 [(2,t180104),(8,t180105)])
theorem t148345_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,6,10,0,7,4] [] [] t148345 = true := by
  dsimp only [t148345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180103_ok,t180104_ok,t180105_ok]
  decide +kernel
def t148344 : CertTree := (.conflictDup 4 6 7 9)
theorem t148344_ok : checkTreeNode 12 85 12 [2,1,0,5,10,8,6,11,7,9,4] [] [] t148344 = true := by
  decide +kernel
def t148343 : CertTree := (.conflictDup 2 4 8 10)
theorem t148343_ok : checkTreeNode 12 85 12 [2,1,11,5,10,8,6,0,7,9,4] [] [] t148343 = true := by
  decide +kernel
def t148342 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148342_ok : checkTreeNode 12 85 12 [2,1,0,5,10,8,6,0,7,9,4] [11] [] t148342 = true := by
  decide +kernel
def t108729 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t108729_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,6,10,8,7,4] [] [] t108729 = true := by
  decide +kernel
def t108728 : CertTree := (.conflictDup 4 6 8 11)
theorem t108728_ok : checkTreeNode 12 85 11 [2,1,0,5,9,10,6,0,8,7,4] [] [] t108728 = true := by
  decide +kernel
def t108727 : CertTree := (.conflictDup 1 3 9 11)
theorem t108727_ok : checkTreeNode 12 85 11 [2,1,10,5,9,0,6,0,8,7,4] [] [] t108727 = true := by
  decide +kernel
def t108726 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108726_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,6,0,8,7,4] [10] [] t108726 = true := by
  decide +kernel
def t108725 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t108725_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,6,8,10,7,4] [] [] t108725 = true := by
  decide +kernel
def t108724 : CertTree := (.conflictDup 3 5 5 7)
theorem t108724_ok : checkTreeNode 12 85 11 [2,1,0,5,10,9,6,8,0,7,4] [] [] t108724 = true := by
  decide +kernel
def t108723 : CertTree := (.conflictDup 1 3 9 11)
theorem t108723_ok : checkTreeNode 12 85 11 [2,1,10,5,0,9,6,8,0,7,4] [] [] t108723 = true := by
  decide +kernel
def t108722 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108722_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,6,8,0,7,4] [10] [] t108722 = true := by
  decide +kernel
def t108721 : CertTree := (.conflictDup 6 8 8 10)
theorem t108721_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,6,10,9,7,4] [] [] t108721 = true := by
  decide +kernel
def t108720 : CertTree := (.advance 9 11 t148347)
theorem t108720_ok : checkTreeNode 12 85 11 [2,1,0,5,10,8,6,0,9,7,4] [] [] t108720 = true := by
  dsimp only [t108720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148347_ok]
  decide +kernel
def t108719 : CertTree := (.conflictDup 1 3 9 11)
theorem t108719_ok : checkTreeNode 12 85 11 [2,1,10,5,0,8,6,0,9,7,4] [] [] t108719 = true := by
  decide +kernel
def t108718 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108718_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,6,0,9,7,4] [10] [] t108718 = true := by
  decide +kernel
def t108717 : CertTree := (.advance 9 11 t148346)
theorem t108717_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,6,9,10,7,4] [] [] t108717 = true := by
  dsimp only [t108717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148346_ok]
  decide +kernel
def t108716 : CertTree := (.conflictDup 3 5 6 8)
theorem t108716_ok : checkTreeNode 12 85 11 [2,1,0,5,10,8,6,9,0,7,4] [] [] t108716 = true := by
  decide +kernel
def t108715 : CertTree := (.conflictDup 1 3 9 11)
theorem t108715_ok : checkTreeNode 12 85 11 [2,1,10,5,0,8,6,9,0,7,4] [] [] t108715 = true := by
  decide +kernel
def t108714 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108714_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,6,9,0,7,4] [10] [] t108714 = true := by
  decide +kernel
def t108713 : CertTree := (.conflictDup 6 8 8 10)
theorem t108713_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,6,10,9,7,4] [] [] t108713 = true := by
  decide +kernel
def t108712 : CertTree := (.conflictDup 5 7 8 10)
theorem t108712_ok : checkTreeNode 12 85 11 [2,1,0,5,8,10,6,0,9,7,4] [] [] t108712 = true := by
  decide +kernel
def t108711 : CertTree := (.conflictDup 1 3 9 11)
theorem t108711_ok : checkTreeNode 12 85 11 [2,1,10,5,8,0,6,0,9,7,4] [] [] t108711 = true := by
  decide +kernel
def t108710 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108710_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,6,0,9,7,4] [10] [] t108710 = true := by
  decide +kernel
def t108709 : CertTree := (.conflictDup 4 6 8 10)
theorem t108709_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,6,0,10,7,4] [] [] t108709 = true := by
  decide +kernel
def t108708 : CertTree := (.advance 9 11 t148345)
theorem t108708_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,6,10,0,7,4] [] [] t108708 = true := by
  dsimp only [t108708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148345_ok]
  decide +kernel
def t108707 : CertTree := (.conflictDup 1 3 9 11)
theorem t108707_ok : checkTreeNode 12 85 11 [2,1,10,5,8,9,6,0,0,7,4] [] [] t108707 = true := by
  decide +kernel
def t108706 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t108706_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,6,0,0,7,4] [10] [] t108706 = true := by
  decide +kernel
def t108705 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t108705_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,6,10,7,8,4] [] [] t108705 = true := by
  decide +kernel
def t108704 : CertTree := (.conflictDup 4 6 8 11)
theorem t108704_ok : checkTreeNode 12 85 11 [2,1,0,5,9,10,6,0,7,8,4] [] [] t108704 = true := by
  decide +kernel
def t108703 : CertTree := (.conflictDup 2 4 8 10)
theorem t108703_ok : checkTreeNode 12 85 11 [2,1,10,5,9,0,6,0,7,8,4] [] [] t108703 = true := by
  decide +kernel
def t108702 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108702_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,6,0,7,8,4] [10] [] t108702 = true := by
  decide +kernel
def t108701 : CertTree := (.conflictDup 6 8 8 10)
theorem t108701_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,6,10,7,9,4] [] [] t108701 = true := by
  decide +kernel
def t108700 : CertTree := (.branch false t148342 [(2,t148343),(7,t148344)])
theorem t108700_ok : checkTreeNode 12 85 11 [2,1,0,5,10,8,6,0,7,9,4] [] [] t108700 = true := by
  dsimp only [t108700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148342_ok,t148343_ok,t148344_ok]
  decide +kernel
def t108699 : CertTree := (.conflictDup 0 3 9 11)
theorem t108699_ok : checkTreeNode 12 85 11 [2,1,10,5,0,8,6,0,7,9,4] [] [] t108699 = true := by
  decide +kernel
def t108698 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108698_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,6,0,7,9,4] [10] [] t108698 = true := by
  decide +kernel
def t108697 : CertTree := (.conflictDup 5 8 8 11)
theorem t108697_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,6,7,10,8,4] [] [] t108697 = true := by
  decide +kernel
def t108696 : CertTree := (.conflictDup 3 5 5 7)
theorem t108696_ok : checkTreeNode 12 85 11 [2,1,0,5,10,9,6,7,0,8,4] [] [] t108696 = true := by
  decide +kernel
def t108695 : CertTree := (.conflictDup 0 3 6 8)
theorem t108695_ok : checkTreeNode 12 85 11 [2,1,10,5,0,9,6,7,0,8,4] [] [] t108695 = true := by
  decide +kernel
def t108694 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108694_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,6,7,0,8,4] [10] [] t108694 = true := by
  decide +kernel
def t108693 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t108693_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,6,10,9,8,4] [] [] t108693 = true := by
  decide +kernel
def t108692 : CertTree := (.conflictDup 4 6 8 10)
theorem t108692_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,6,0,9,8,4] [] [] t108692 = true := by
  decide +kernel
def t108691 : CertTree := (.conflictDup 0 3 5 7)
theorem t108691_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,6,0,9,8,4] [] [] t108691 = true := by
  decide +kernel
def t108690 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108690_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,6,0,9,8,4] [10] [] t108690 = true := by
  decide +kernel
def t108689 : CertTree := (.conflictDup 5 8 8 11)
theorem t108689_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,6,9,10,8,4] [] [] t108689 = true := by
  decide +kernel
def t108688 : CertTree := (.conflictDup 3 5 6 8)
theorem t108688_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,6,9,0,8,4] [] [] t108688 = true := by
  decide +kernel
def t108687 : CertTree := (.conflictDup 2 4 6 8)
theorem t108687_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,6,9,0,8,4] [] [] t108687 = true := by
  decide +kernel
def t108686 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108686_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,6,9,0,8,4] [10] [] t108686 = true := by
  decide +kernel
def t108685 : CertTree := (.conflictDup 4 7 8 11)
theorem t108685_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,6,0,10,8,4] [] [] t108685 = true := by
  decide +kernel
def t108684 : CertTree := (.conflictDup 4 6 6 8)
theorem t108684_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,6,10,0,8,4] [] [] t108684 = true := by
  decide +kernel
def t108683 : CertTree := (.conflictDup 0 3 5 7)
theorem t108683_ok : checkTreeNode 12 85 11 [2,1,10,5,9,7,6,0,0,8,4] [] [] t108683 = true := by
  decide +kernel
def t108682 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t108682_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,6,0,0,8,4] [10] [] t108682 = true := by
  decide +kernel
def t70666 : CertTree := (.conflictDup 6 8 8 10)
theorem t70666_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,9,8,7,4] [] [] t70666 = true := by
  decide +kernel
def t70665 : CertTree := (.conflictDup 5 7 8 10)
theorem t70665_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,6,0,8,7,4] [] [] t70665 = true := by
  decide +kernel
def t70664 : CertTree := (.branch false t108726 [(2,t108727),(5,t108728),(7,t108729)])
theorem t70664_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,6,0,8,7,4] [] [] t70664 = true := by
  dsimp only [t70664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108726_ok,t108727_ok,t108728_ok,t108729_ok]
  decide +kernel
def t70663 : CertTree := (.conflictDup 1 4 8 10)
theorem t70663_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,6,0,8,7,4] [] [] t70663 = true := by
  decide +kernel
def t70662 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70662_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,0,8,7,4] [9] [] t70662 = true := by
  decide +kernel
def t70661 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t70661_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,8,9,7,4] [] [] t70661 = true := by
  decide +kernel
def t70660 : CertTree := (.branch false t108722 [(2,t108723),(4,t108724),(8,t108725)])
theorem t70660_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,6,8,0,7,4] [] [] t70660 = true := by
  dsimp only [t70660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108722_ok,t108723_ok,t108724_ok,t108725_ok]
  decide +kernel
def t70659 : CertTree := (.conflictDup 3 5 6 8)
theorem t70659_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,6,8,0,7,4] [] [] t70659 = true := by
  decide +kernel
def t70658 : CertTree := (.conflictDup 2 4 6 8)
theorem t70658_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,6,8,0,7,4] [] [] t70658 = true := by
  decide +kernel
def t70657 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70657_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,8,0,7,4] [9] [] t70657 = true := by
  decide +kernel
def t70656 : CertTree := (.branch false t108718 [(2,t108719),(4,t108720),(7,t108721)])
theorem t70656_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,0,9,7,4] [] [] t70656 = true := by
  dsimp only [t70656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108718_ok,t108719_ok,t108720_ok,t108721_ok]
  decide +kernel
def t70655 : CertTree := (.branch false t108714 [(2,t108715),(4,t108716),(8,t108717)])
theorem t70655_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,9,0,7,4] [] [] t70655 = true := by
  dsimp only [t70655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108714_ok,t108715_ok,t108716_ok,t108717_ok]
  decide +kernel
def t70654 : CertTree := (.conflictDup 3 5 5 7)
theorem t70654_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,6,0,0,7,4] [] [] t70654 = true := by
  decide +kernel
def t70653 : CertTree := (.conflictDup 2 4 5 7)
theorem t70653_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,6,0,0,7,4] [] [] t70653 = true := by
  decide +kernel
def t70652 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70652_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,0,0,7,4] [9] [] t70652 = true := by
  decide +kernel
def t70651 : CertTree := (.branch false t108710 [(2,t108711),(5,t108712),(7,t108713)])
theorem t70651_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,6,0,9,7,4] [] [] t70651 = true := by
  dsimp only [t70651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108710_ok,t108711_ok,t108712_ok,t108713_ok]
  decide +kernel
def t70650 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t70650_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,6,9,0,7,4] [] [] t70650 = true := by
  decide +kernel
def t70649 : CertTree := (.branch false t108706 [(2,t108707),(7,t108708),(8,t108709)])
theorem t70649_ok : checkTreeNode 12 85 10 [2,1,0,5,8,9,6,0,0,7,4] [] [] t70649 = true := by
  dsimp only [t70649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108706_ok,t108707_ok,t108708_ok,t108709_ok]
  decide +kernel
def t70648 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t70648_ok : checkTreeNode 12 85 10 [2,1,9,5,8,0,6,0,0,7,4] [] [] t70648 = true := by
  decide +kernel
def t70647 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70647_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,6,0,0,7,4] [9] [] t70647 = true := by
  decide +kernel
def t70646 : CertTree := (.conflictDup 6 8 8 10)
theorem t70646_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,9,7,8,4] [] [] t70646 = true := by
  decide +kernel
def t70645 : CertTree := (.conflictDup 5 7 8 10)
theorem t70645_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,6,0,7,8,4] [] [] t70645 = true := by
  decide +kernel
def t70644 : CertTree := (.branch false t108702 [(2,t108703),(5,t108704),(7,t108705)])
theorem t70644_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,6,0,7,8,4] [] [] t70644 = true := by
  dsimp only [t70644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108702_ok,t108703_ok,t108704_ok,t108705_ok]
  decide +kernel
def t70643 : CertTree := (.conflictDup 0 3 9 11)
theorem t70643_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,6,0,7,8,4] [] [] t70643 = true := by
  decide +kernel
def t70642 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70642_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,0,7,8,4] [9] [] t70642 = true := by
  decide +kernel
def t70641 : CertTree := (.branch false t108698 [(2,t108699),(4,t108700),(7,t108701)])
theorem t70641_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,0,7,9,4] [] [] t70641 = true := by
  dsimp only [t70641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108698_ok,t108699_ok,t108700_ok,t108701_ok]
  decide +kernel
def t70640 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70640_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,9,7,0,4] [] [] t70640 = true := by
  decide +kernel
def t70639 : CertTree := (.conflictDup 3 5 5 7)
theorem t70639_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,6,0,7,0,4] [] [] t70639 = true := by
  decide +kernel
def t70638 : CertTree := (.conflictDup 2 4 5 7)
theorem t70638_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,6,0,7,0,4] [] [] t70638 = true := by
  decide +kernel
def t70637 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70637_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,0,7,0,4] [9] [] t70637 = true := by
  decide +kernel
def t70636 : CertTree := (.conflictDup 3 5 9 11)
theorem t70636_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,6,0,7,9,4] [] [] t70636 = true := by
  decide +kernel
def t70635 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70635_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,6,9,7,0,4] [] [] t70635 = true := by
  decide +kernel
def t70634 : CertTree := (.dual 9999 [(833,p 0x5cb524b948389418420a2c518828c2),(278,p 0x2e5a9254941c420c2c518828c2)] [])
theorem t70634_ok : checkTreeNode 12 85 10 [2,1,0,5,8,9,6,0,7,0,4] [] [] t70634 = true := by
  decide +kernel
def t70633 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t70633_ok : checkTreeNode 12 85 10 [2,1,9,5,8,0,6,0,7,0,4] [] [] t70633 = true := by
  decide +kernel
def t70632 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t70632_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,6,0,7,0,4] [9] [] t70632 = true := by
  decide +kernel
def t70631 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t70631_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,7,9,8,4] [] [] t70631 = true := by
  decide +kernel
def t70630 : CertTree := (.branch false t108694 [(2,t108695),(4,t108696),(8,t108697)])
theorem t70630_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,6,7,0,8,4] [] [] t70630 = true := by
  dsimp only [t70630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108694_ok,t108695_ok,t108696_ok,t108697_ok]
  decide +kernel
def t70629 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70629_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,6,7,0,8,4] [] [] t70629 = true := by
  decide +kernel
def t70628 : CertTree := (.conflictDup 0 3 9 11)
theorem t70628_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,6,7,0,8,4] [] [] t70628 = true := by
  decide +kernel
def t70627 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70627_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,6,7,0,8,4] [9] [] t70627 = true := by
  decide +kernel
def t70626 : CertTree := (.conflictDup 6 8 9 11)
theorem t70626_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,7,0,9,4] [] [] t70626 = true := by
  decide +kernel
def t70625 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70625_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,7,9,0,4] [] [] t70625 = true := by
  decide +kernel
def t70624 : CertTree := (.conflictDup 3 5 5 7)
theorem t70624_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,6,7,0,0,4] [] [] t70624 = true := by
  decide +kernel
def t70623 : CertTree := (.conflictDup 2 4 5 7)
theorem t70623_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,6,7,0,0,4] [] [] t70623 = true := by
  decide +kernel
def t70622 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70622_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,6,7,0,0,4] [9] [] t70622 = true := by
  decide +kernel
def t70621 : CertTree := (.branch false t108690 [(2,t108691),(4,t108692),(7,t108693)])
theorem t70621_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,0,9,8,4] [] [] t70621 = true := by
  dsimp only [t70621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108690_ok,t108691_ok,t108692_ok,t108693_ok]
  decide +kernel
def t70620 : CertTree := (.branch false t108686 [(2,t108687),(4,t108688),(8,t108689)])
theorem t70620_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,9,0,8,4] [] [] t70620 = true := by
  dsimp only [t70620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108686_ok,t108687_ok,t108688_ok,t108689_ok]
  decide +kernel
def t70619 : CertTree := (.branch false t108682 [(2,t108683),(7,t108684),(8,t108685)])
theorem t70619_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,6,0,0,8,4] [] [] t70619 = true := by
  dsimp only [t70619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108682_ok,t108683_ok,t108684_ok,t108685_ok]
  decide +kernel
def t70618 : CertTree := (.conflictDup 0 3 9 11)
theorem t70618_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,6,0,0,8,4] [] [] t70618 = true := by
  decide +kernel
def t70617 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70617_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,0,0,8,4] [9] [] t70617 = true := by
  decide +kernel
def t70616 : CertTree := (.conflictDup 5 7 9 11)
theorem t70616_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,0,8,9,4] [] [] t70616 = true := by
  decide +kernel
def t70615 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70615_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,9,8,0,4] [] [] t70615 = true := by
  decide +kernel
def t70614 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t70614_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,6,0,8,0,4] [] [] t70614 = true := by
  decide +kernel
def t70613 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t70613_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,6,0,8,0,4] [] [] t70613 = true := by
  decide +kernel
def t70612 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70612_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,0,8,0,4] [9] [] t70612 = true := by
  decide +kernel
def t70611 : CertTree := (.conflictDup 5 7 9 11)
theorem t70611_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,8,0,9,4] [] [] t70611 = true := by
  decide +kernel
def t70610 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70610_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,8,9,0,4] [] [] t70610 = true := by
  decide +kernel
def t70609 : CertTree := (.conflictDup 3 5 6 8)
theorem t70609_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,6,8,0,0,4] [] [] t70609 = true := by
  decide +kernel
def t70608 : CertTree := (.conflictDup 2 4 6 8)
theorem t70608_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,6,8,0,0,4] [] [] t70608 = true := by
  decide +kernel
def t70607 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70607_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,6,8,0,0,4] [9] [] t70607 = true := by
  decide +kernel
def t37995 : CertTree := (.branch false t70662 [(2,t70663),(4,t70664),(5,t70665),(7,t70666)])
theorem t37995_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,0,8,7,4] [] [] t37995 = true := by
  dsimp only [t37995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70662_ok,t70663_ok,t70664_ok,t70665_ok,t70666_ok]
  decide +kernel
def t37994 : CertTree := (.branch false t70657 [(2,t70658),(4,t70659),(5,t70660),(8,t70661)])
theorem t37994_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,8,0,7,4] [] [] t37994 = true := by
  dsimp only [t37994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70657_ok,t70658_ok,t70659_ok,t70660_ok,t70661_ok]
  decide +kernel
def t37993 : CertTree := (.branch false t70652 [(2,t70653),(4,t70654),(7,t70655),(8,t70656)])
theorem t37993_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,6,0,0,7,4] [] [] t37993 = true := by
  dsimp only [t37993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70652_ok,t70653_ok,t70654_ok,t70655_ok,t70656_ok]
  decide +kernel
def t37992 : CertTree := (.branch false t70647 [(2,t70648),(5,t70649),(7,t70650),(8,t70651)])
theorem t37992_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,6,0,0,7,4] [] [] t37992 = true := by
  dsimp only [t37992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70647_ok,t70648_ok,t70649_ok,t70650_ok,t70651_ok]
  decide +kernel
def t37991 : CertTree := (.conflictDup 0 3 9 11)
theorem t37991_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,6,0,0,7,4] [] [] t37991 = true := by
  decide +kernel
def t37990 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37990_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,0,0,7,4] [8] [] t37990 = true := by
  decide +kernel
def t37989 : CertTree := (.branch false t70642 [(2,t70643),(4,t70644),(5,t70645),(7,t70646)])
theorem t37989_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,0,7,8,4] [] [] t37989 = true := by
  dsimp only [t37989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70642_ok,t70643_ok,t70644_ok,t70645_ok,t70646_ok]
  decide +kernel
def t37988 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t37988_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,8,7,0,4] [] [] t37988 = true := by
  decide +kernel
def t37987 : CertTree := (.branch false t70637 [(2,t70638),(4,t70639),(7,t70640),(9,t70641)])
theorem t37987_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,6,0,7,0,4] [] [] t37987 = true := by
  dsimp only [t37987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70637_ok,t70638_ok,t70639_ok,t70640_ok,t70641_ok]
  decide +kernel
def t37986 : CertTree := (.branch false t70632 [(2,t70633),(5,t70634),(7,t70635),(9,t70636)])
theorem t37986_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,6,0,7,0,4] [] [] t37986 = true := by
  dsimp only [t37986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70632_ok,t70633_ok,t70634_ok,t70635_ok,t70636_ok]
  decide +kernel
def t37985 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t37985_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,6,0,7,0,4] [] [] t37985 = true := by
  decide +kernel
def t37984 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t37984_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,0,7,0,4] [8] [] t37984 = true := by
  decide +kernel
def t37983 : CertTree := (.branch false t70627 [(2,t70628),(4,t70629),(5,t70630),(8,t70631)])
theorem t37983_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,7,0,8,4] [] [] t37983 = true := by
  dsimp only [t37983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70627_ok,t70628_ok,t70629_ok,t70630_ok,t70631_ok]
  decide +kernel
def t37982 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e314824418820c2)] [])
theorem t37982_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,7,8,0,4] [] [] t37982 = true := by
  decide +kernel
def t37981 : CertTree := (.branch false t70622 [(2,t70623),(4,t70624),(8,t70625),(9,t70626)])
theorem t37981_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,6,7,0,0,4] [] [] t37981 = true := by
  dsimp only [t37981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70622_ok,t70623_ok,t70624_ok,t70625_ok,t70626_ok]
  decide +kernel
def t37980 : CertTree := (.conflictDup 3 5 6 8)
theorem t37980_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,6,7,0,0,4] [] [] t37980 = true := by
  decide +kernel
def t37979 : CertTree := (.conflictDup 2 4 6 8)
theorem t37979_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,6,7,0,0,4] [] [] t37979 = true := by
  decide +kernel
def t37978 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t37978_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,6,7,0,0,4] [8] [] t37978 = true := by
  decide +kernel
def t37977 : CertTree := (.branch false t70617 [(2,t70618),(4,t70619),(7,t70620),(8,t70621)])
theorem t37977_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,6,0,0,8,4] [] [] t37977 = true := by
  dsimp only [t37977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70617_ok,t70618_ok,t70619_ok,t70620_ok,t70621_ok]
  decide +kernel
def t37976 : CertTree := (.branch false t70612 [(2,t70613),(4,t70614),(7,t70615),(9,t70616)])
theorem t37976_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,6,0,8,0,4] [] [] t37976 = true := by
  dsimp only [t37976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70612_ok,t70613_ok,t70614_ok,t70615_ok,t70616_ok]
  decide +kernel
def t37975 : CertTree := (.branch false t70607 [(2,t70608),(4,t70609),(8,t70610),(9,t70611)])
theorem t37975_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,6,8,0,0,4] [] [] t37975 = true := by
  dsimp only [t37975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70607_ok,t70608_ok,t70609_ok,t70610_ok,t70611_ok]
  decide +kernel
def t37974 : CertTree := (.conflictDup 3 5 5 7)
theorem t37974_ok : checkTreeNode 12 85 9 [2,1,0,5,8,7,6,0,0,0,4] [] [] t37974 = true := by
  decide +kernel
def t37973 : CertTree := (.conflictDup 2 4 5 7)
theorem t37973_ok : checkTreeNode 12 85 9 [2,1,8,5,0,7,6,0,0,0,4] [] [] t37973 = true := by
  decide +kernel
def t37972 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t37972_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,6,0,0,0,4] [8] [] t37972 = true := by
  decide +kernel
def t37971 : CertTree := (.conflictDup 3 5 9 11)
theorem t37971_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,6,0,0,8,4] [] [] t37971 = true := by
  decide +kernel
def t37970 : CertTree := (.dual 10000 [(741,p 0x172d492e520e4c831439882c518828c2),(370,p 0x172d492e4a0e44731439882c518828c2),(741,p 0xa528318c)] [])
theorem t37970_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,6,0,8,0,4] [] [] t37970 = true := by
  decide +kernel
def t37969 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t37969_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,6,8,0,0,4] [] [] t37969 = true := by
  decide +kernel
def t37968 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t37968_ok : checkTreeNode 12 85 9 [2,1,0,5,7,8,6,0,0,0,4] [] [] t37968 = true := by
  decide +kernel
def t37967 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t37967_ok : checkTreeNode 12 85 9 [2,1,8,5,7,0,6,0,0,0,4] [] [] t37967 = true := by
  decide +kernel
def t37966 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t37966_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,6,0,0,0,4] [8] [] t37966 = true := by
  decide +kernel
def t19063 : CertTree := (.branch false t37990 [(2,t37991),(4,t37992),(5,t37993),(7,t37994),(8,t37995)])
theorem t19063_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,6,0,0,7,4] [] [] t19063 = true := by
  dsimp only [t19063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37990_ok,t37991_ok,t37992_ok,t37993_ok,t37994_ok,t37995_ok]
  decide +kernel
def t19062 : CertTree := (.branch false t37984 [(2,t37985),(4,t37986),(5,t37987),(7,t37988),(9,t37989)])
theorem t19062_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,6,0,7,0,4] [] [] t19062 = true := by
  dsimp only [t19062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37984_ok,t37985_ok,t37986_ok,t37987_ok,t37988_ok,t37989_ok]
  decide +kernel
def t19061 : CertTree := (.branch false t37978 [(2,t37979),(4,t37980),(5,t37981),(8,t37982),(9,t37983)])
theorem t19061_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,6,7,0,0,4] [] [] t19061 = true := by
  dsimp only [t19061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37978_ok,t37979_ok,t37980_ok,t37981_ok,t37982_ok,t37983_ok]
  decide +kernel
def t19060 : CertTree := (.branch false t37972 [(2,t37973),(4,t37974),(7,t37975),(8,t37976),(9,t37977)])
theorem t19060_ok : checkTreeNode 12 85 8 [2,1,0,5,0,7,6,0,0,0,4] [] [] t19060 = true := by
  dsimp only [t19060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37972_ok,t37973_ok,t37974_ok,t37975_ok,t37976_ok,t37977_ok]
  decide +kernel
def t19059 : CertTree := (.branch false t37966 [(2,t37967),(5,t37968),(7,t37969),(8,t37970),(9,t37971)])
theorem t19059_ok : checkTreeNode 12 85 8 [2,1,0,5,7,0,6,0,0,0,4] [] [] t19059 = true := by
  dsimp only [t19059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37966_ok,t37967_ok,t37968_ok,t37969_ok,t37970_ok,t37971_ok]
  decide +kernel
def t19058 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t19058_ok : checkTreeNode 12 85 8 [2,1,7,5,0,0,6,0,0,0,4] [] [] t19058 = true := by
  decide +kernel
def t19057 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19057_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,6,0,0,0,4] [7] [] t19057 = true := by
  decide +kernel
def t8848 : CertTree := (.branch false t19057 [(2,t19058),(4,t19059),(5,t19060),(7,t19061),(8,t19062),(9,t19063)])
theorem t8848_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,6,0,0,0,4] [] [] t8848 = true := by
  dsimp only [t8848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19057_ok,t19058_ok,t19059_ok,t19060_ok,t19061_ok,t19062_ok,t19063_ok]
  decide +kernel
end Pure12L85
