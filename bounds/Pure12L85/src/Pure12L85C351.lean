import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205871 : CertTree := (.conflictDup 0 4 7 11)
theorem t205871_ok : checkTreeNode 12 85 15 [1,11,10,7,0,5,3,14,9,4,2] [] [] t205871 = true := by
  decide +kernel
def t205870 : CertTree := (.conflictDup 0 3 4 7)
theorem t205870_ok : checkTreeNode 12 85 15 [1,11,10,7,14,5,3,0,9,4,2] [] [] t205870 = true := by
  decide +kernel
def t205869 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205869_ok : checkTreeNode 12 85 15 [1,11,10,7,0,5,3,0,9,4,2] [14] [] t205869 = true := by
  decide +kernel
def t205868 : CertTree := (.conflictDup 3 7 7 10)
theorem t205868_ok : checkTreeNode 12 85 15 [1,10,0,7,12,5,3,14,9,4,2] [] [] t205868 = true := by
  decide +kernel
def t205867 : CertTree := (.conflictDup 1 3 3 6)
theorem t205867_ok : checkTreeNode 12 85 15 [1,10,14,7,12,5,3,0,9,4,2] [] [] t205867 = true := by
  decide +kernel
def t205866 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205866_ok : checkTreeNode 12 85 15 [1,10,0,7,12,5,3,0,9,4,2] [14] [] t205866 = true := by
  decide +kernel
def t205865 : CertTree := (.conflictDup 1 4 7 11)
theorem t205865_ok : checkTreeNode 12 85 15 [1,10,12,7,0,5,3,14,9,4,2] [] [] t205865 = true := by
  decide +kernel
def t205864 : CertTree := (.conflictDup 1 3 4 7)
theorem t205864_ok : checkTreeNode 12 85 15 [1,10,12,7,14,5,3,0,9,4,2] [] [] t205864 = true := by
  decide +kernel
def t205863 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205863_ok : checkTreeNode 12 85 15 [1,10,12,7,0,5,3,0,9,4,2] [14] [] t205863 = true := by
  decide +kernel
def t205862 : CertTree := (.conflictDup 1 3 8 11)
theorem t205862_ok : checkTreeNode 12 85 15 [1,11,9,7,0,5,3,10,14,4,2] [] [] t205862 = true := by
  decide +kernel
def t205861 : CertTree := (.conflictDup 0 3 3 5)
theorem t205861_ok : checkTreeNode 12 85 15 [1,11,9,7,14,5,3,10,0,4,2] [] [] t205861 = true := by
  decide +kernel
def t205860 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205860_ok : checkTreeNode 12 85 15 [1,11,9,7,0,5,3,10,0,4,2] [14] [] t205860 = true := by
  decide +kernel
def t205859 : CertTree := (.conflictDup 0 4 7 11)
theorem t205859_ok : checkTreeNode 12 85 15 [1,11,7,10,0,5,3,14,9,4,2] [] [] t205859 = true := by
  decide +kernel
def t205858 : CertTree := (.conflictDup 0 3 4 6)
theorem t205858_ok : checkTreeNode 12 85 15 [1,11,7,10,14,5,3,0,9,4,2] [] [] t205858 = true := by
  decide +kernel
def t205857 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205857_ok : checkTreeNode 12 85 15 [1,11,7,10,0,5,3,0,9,4,2] [14] [] t205857 = true := by
  decide +kernel
def t196021 : CertTree := (.branch false t205869 [(4,t205870),(7,t205871)])
theorem t196021_ok : checkTreeNode 12 85 14 [1,11,10,7,0,5,3,0,9,4,2] [] [] t196021 = true := by
  dsimp only [t196021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205869_ok,t205870_ok,t205871_ok]
  decide +kernel
def t196020 : CertTree := (.branch false t205866 [(2,t205867),(7,t205868)])
theorem t196020_ok : checkTreeNode 12 85 14 [1,10,0,7,12,5,3,0,9,4,2] [] [] t196020 = true := by
  dsimp only [t196020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205866_ok,t205867_ok,t205868_ok]
  decide +kernel
def t196019 : CertTree := (.branch false t205863 [(4,t205864),(7,t205865)])
theorem t196019_ok : checkTreeNode 12 85 14 [1,10,12,7,0,5,3,0,9,4,2] [] [] t196019 = true := by
  dsimp only [t196019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205863_ok,t205864_ok,t205865_ok]
  decide +kernel
def t196018 : CertTree := (.branch false t205860 [(4,t205861),(8,t205862)])
theorem t196018_ok : checkTreeNode 12 85 14 [1,11,9,7,0,5,3,10,0,4,2] [] [] t196018 = true := by
  dsimp only [t196018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205860_ok,t205861_ok,t205862_ok]
  decide +kernel
def t196017 : CertTree := (.conflictDup 1 4 7 10)
theorem t196017_ok : checkTreeNode 12 85 14 [1,9,12,7,0,5,3,13,11,4,2] [] [] t196017 = true := by
  decide +kernel
def t196016 : CertTree := (.conflictDup 1 3 4 7)
theorem t196016_ok : checkTreeNode 12 85 14 [1,9,12,7,13,5,3,0,11,4,2] [] [] t196016 = true := by
  decide +kernel
def t196015 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t196015_ok : checkTreeNode 12 85 14 [1,9,12,7,0,5,3,0,11,4,2] [13] [] t196015 = true := by
  decide +kernel
def t196014 : CertTree := (.conflictDup 4 7 8 11)
theorem t196014_ok : checkTreeNode 12 85 14 [1,9,0,7,11,5,3,12,13,4,2] [] [] t196014 = true := by
  decide +kernel
def t196013 : CertTree := (.conflictDup 2 4 5 8)
theorem t196013_ok : checkTreeNode 12 85 14 [1,9,13,7,11,5,3,12,0,4,2] [] [] t196013 = true := by
  decide +kernel
def t196012 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196012_ok : checkTreeNode 12 85 14 [1,9,0,7,11,5,3,12,0,4,2] [13] [] t196012 = true := by
  decide +kernel
def t196011 : CertTree := (.branch false t205857 [(4,t205858),(7,t205859)])
theorem t196011_ok : checkTreeNode 12 85 14 [1,11,7,10,0,5,3,0,9,4,2] [] [] t196011 = true := by
  dsimp only [t196011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205857_ok,t205858_ok,t205859_ok]
  decide +kernel
def t196010 : CertTree := (.conflictDup 1 3 8 10)
theorem t196010_ok : checkTreeNode 12 85 14 [1,10,7,9,0,5,3,12,13,4,2] [] [] t196010 = true := by
  decide +kernel
def t196009 : CertTree := (.conflictDup 0 3 4 6)
theorem t196009_ok : checkTreeNode 12 85 14 [1,10,7,9,13,5,3,12,0,4,2] [] [] t196009 = true := by
  decide +kernel
def t196008 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196008_ok : checkTreeNode 12 85 14 [1,10,7,9,0,5,3,12,0,4,2] [13] [] t196008 = true := by
  decide +kernel
def t196007 : CertTree := (.conflictDup 0 3 8 10)
theorem t196007_ok : checkTreeNode 12 85 14 [1,9,7,11,0,5,3,12,13,4,2] [] [] t196007 = true := by
  decide +kernel
def t196006 : CertTree := (.conflictDup 2 4 4 6)
theorem t196006_ok : checkTreeNode 12 85 14 [1,9,7,11,13,5,3,12,0,4,2] [] [] t196006 = true := by
  decide +kernel
def t196005 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196005_ok : checkTreeNode 12 85 14 [1,9,7,11,0,5,3,12,0,4,2] [13] [] t196005 = true := by
  decide +kernel
def t175659 : CertTree := (.conflictDup 6 8 8 11)
theorem t175659_ok : checkTreeNode 12 85 13 [1,0,10,7,11,5,3,12,9,4,2] [] [] t175659 = true := by
  decide +kernel
def t175658 : CertTree := (.conflictDup 0 2 8 10)
theorem t175658_ok : checkTreeNode 12 85 13 [1,12,10,7,11,5,3,0,9,4,2] [] [] t175658 = true := by
  decide +kernel
def t175657 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t175657_ok : checkTreeNode 12 85 13 [1,0,10,7,11,5,3,0,9,4,2] [12] [] t175657 = true := by
  decide +kernel
def t175656 : CertTree := (.advance 8 10 t196021)
theorem t175656_ok : checkTreeNode 12 85 13 [1,11,10,7,0,5,3,0,9,4,2] [] [] t175656 = true := by
  dsimp only [t175656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196021_ok]
  decide +kernel
def t175655 : CertTree := (.conflictDup 6 8 8 11)
theorem t175655_ok : checkTreeNode 12 85 13 [1,10,0,7,0,5,3,12,9,4,2] [] [] t175655 = true := by
  decide +kernel
def t175654 : CertTree := (.advance 8 10 t196020)
theorem t175654_ok : checkTreeNode 12 85 13 [1,10,0,7,12,5,3,0,9,4,2] [] [] t175654 = true := by
  dsimp only [t175654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196020_ok]
  decide +kernel
def t175653 : CertTree := (.advance 8 10 t196019)
theorem t175653_ok : checkTreeNode 12 85 13 [1,10,12,7,0,5,3,0,9,4,2] [] [] t175653 = true := by
  dsimp only [t175653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196019_ok]
  decide +kernel
def t175652 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175652_ok : checkTreeNode 12 85 13 [1,10,0,7,0,5,3,0,9,4,2] [12] [] t175652 = true := by
  decide +kernel
def t175651 : CertTree := (.conflictDup 3 5 8 10)
theorem t175651_ok : checkTreeNode 12 85 13 [1,10,0,7,9,5,3,0,12,4,2] [] [] t175651 = true := by
  decide +kernel
def t175650 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t175650_ok : checkTreeNode 12 85 13 [1,10,0,7,9,5,3,12,0,4,2] [] [] t175650 = true := by
  decide +kernel
def t175649 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t175649_ok : checkTreeNode 12 85 13 [1,10,12,7,9,5,3,0,0,4,2] [] [] t175649 = true := by
  decide +kernel
def t175648 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175648_ok : checkTreeNode 12 85 13 [1,10,0,7,9,5,3,0,0,4,2] [12] [] t175648 = true := by
  decide +kernel
def t175647 : CertTree := (.advance 6 8 t196018)
theorem t175647_ok : checkTreeNode 12 85 13 [1,11,9,7,0,5,3,10,0,4,2] [] [] t175647 = true := by
  dsimp only [t175647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196018_ok]
  decide +kernel
def t175646 : CertTree := (.conflictDup 2 4 8 10)
theorem t175646_ok : checkTreeNode 12 85 13 [1,10,9,7,0,5,3,0,12,4,2] [] [] t175646 = true := by
  decide +kernel
def t175645 : CertTree := (.conflictDup 0 3 5 8)
theorem t175645_ok : checkTreeNode 12 85 13 [1,10,9,7,0,5,3,12,0,4,2] [] [] t175645 = true := by
  decide +kernel
def t175644 : CertTree := (.conflictDup 0 3 4 7)
theorem t175644_ok : checkTreeNode 12 85 13 [1,10,9,7,12,5,3,0,0,4,2] [] [] t175644 = true := by
  decide +kernel
def t175643 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175643_ok : checkTreeNode 12 85 13 [1,10,9,7,0,5,3,0,0,4,2] [12] [] t175643 = true := by
  decide +kernel
def t175642 : CertTree := (.conflictDup 6 8 8 10)
theorem t175642_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,3,12,11,4,2] [] [] t175642 = true := by
  decide +kernel
def t175641 : CertTree := (.conflictDup 4 6 8 11)
theorem t175641_ok : checkTreeNode 12 85 13 [1,9,0,7,12,5,3,0,11,4,2] [] [] t175641 = true := by
  decide +kernel
def t175640 : CertTree := (.branch false t196015 [(4,t196016),(7,t196017)])
theorem t175640_ok : checkTreeNode 12 85 13 [1,9,12,7,0,5,3,0,11,4,2] [] [] t175640 = true := by
  dsimp only [t175640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196015_ok,t196016_ok,t196017_ok]
  decide +kernel
def t175639 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175639_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,3,0,11,4,2] [12] [] t175639 = true := by
  decide +kernel
def t175638 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t175638_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,3,11,12,4,2] [] [] t175638 = true := by
  decide +kernel
def t175637 : CertTree := (.conflictDup 3 5 5 8)
theorem t175637_ok : checkTreeNode 12 85 13 [1,9,0,7,12,5,3,11,0,4,2] [] [] t175637 = true := by
  decide +kernel
def t175636 : CertTree := (.conflictDup 2 4 5 8)
theorem t175636_ok : checkTreeNode 12 85 13 [1,9,12,7,0,5,3,11,0,4,2] [] [] t175636 = true := by
  decide +kernel
def t175635 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175635_ok : checkTreeNode 12 85 13 [1,9,0,7,0,5,3,11,0,4,2] [12] [] t175635 = true := by
  decide +kernel
def t175634 : CertTree := (.conflictDup 3 5 8 11)
theorem t175634_ok : checkTreeNode 12 85 13 [1,9,0,7,11,5,3,0,12,4,2] [] [] t175634 = true := by
  decide +kernel
def t175633 : CertTree := (.branch false t196012 [(2,t196013),(8,t196014)])
theorem t175633_ok : checkTreeNode 12 85 13 [1,9,0,7,11,5,3,12,0,4,2] [] [] t175633 = true := by
  dsimp only [t175633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196012_ok,t196013_ok,t196014_ok]
  decide +kernel
def t175632 : CertTree := (.conflictDup 2 4 4 7)
theorem t175632_ok : checkTreeNode 12 85 13 [1,9,12,7,11,5,3,0,0,4,2] [] [] t175632 = true := by
  decide +kernel
def t175631 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175631_ok : checkTreeNode 12 85 13 [1,9,0,7,11,5,3,0,0,4,2] [12] [] t175631 = true := by
  decide +kernel
def t175630 : CertTree := (.conflictDup 2 4 8 11)
theorem t175630_ok : checkTreeNode 12 85 13 [1,9,11,7,0,5,3,0,12,4,2] [] [] t175630 = true := by
  decide +kernel
def t175629 : CertTree := (.conflictDup 1 3 5 8)
theorem t175629_ok : checkTreeNode 12 85 13 [1,9,11,7,0,5,3,12,0,4,2] [] [] t175629 = true := by
  decide +kernel
def t175628 : CertTree := (.conflictDup 1 3 4 7)
theorem t175628_ok : checkTreeNode 12 85 13 [1,9,11,7,12,5,3,0,0,4,2] [] [] t175628 = true := by
  decide +kernel
def t175627 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175627_ok : checkTreeNode 12 85 13 [1,9,11,7,0,5,3,0,0,4,2] [12] [] t175627 = true := by
  decide +kernel
def t175626 : CertTree := (.conflictDup 6 8 8 11)
theorem t175626_ok : checkTreeNode 12 85 13 [1,0,7,10,11,5,3,12,9,4,2] [] [] t175626 = true := by
  decide +kernel
def t175625 : CertTree := (.conflictDup 0 2 8 10)
theorem t175625_ok : checkTreeNode 12 85 13 [1,12,7,10,11,5,3,0,9,4,2] [] [] t175625 = true := by
  decide +kernel
def t175624 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t175624_ok : checkTreeNode 12 85 13 [1,0,7,10,11,5,3,0,9,4,2] [12] [] t175624 = true := by
  decide +kernel
def t175623 : CertTree := (.advance 8 10 t196011)
theorem t175623_ok : checkTreeNode 12 85 13 [1,11,7,10,0,5,3,0,9,4,2] [] [] t175623 = true := by
  dsimp only [t175623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196011_ok]
  decide +kernel
def t175622 : CertTree := (.conflictDup 0 3 8 11)
theorem t175622_ok : checkTreeNode 12 85 13 [1,10,7,9,0,5,3,0,12,4,2] [] [] t175622 = true := by
  decide +kernel
def t175621 : CertTree := (.branch false t196008 [(4,t196009),(8,t196010)])
theorem t175621_ok : checkTreeNode 12 85 13 [1,10,7,9,0,5,3,12,0,4,2] [] [] t175621 = true := by
  dsimp only [t175621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196008_ok,t196009_ok,t196010_ok]
  decide +kernel
def t175620 : CertTree := (.conflictDup 1 3 4 6)
theorem t175620_ok : checkTreeNode 12 85 13 [1,10,7,9,12,5,3,0,0,4,2] [] [] t175620 = true := by
  decide +kernel
def t175619 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175619_ok : checkTreeNode 12 85 13 [1,10,7,9,0,5,3,0,0,4,2] [12] [] t175619 = true := by
  decide +kernel
def t175618 : CertTree := (.conflictDup 1 3 8 10)
theorem t175618_ok : checkTreeNode 12 85 13 [1,9,7,0,0,5,3,11,12,4,2] [] [] t175618 = true := by
  decide +kernel
def t175617 : CertTree := (.conflictDup 0 3 4 6)
theorem t175617_ok : checkTreeNode 12 85 13 [1,9,7,0,12,5,3,11,0,4,2] [] [] t175617 = true := by
  decide +kernel
def t175616 : CertTree := (.conflictDup 2 4 5 8)
theorem t175616_ok : checkTreeNode 12 85 13 [1,9,7,12,0,5,3,11,0,4,2] [] [] t175616 = true := by
  decide +kernel
def t175615 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t175615_ok : checkTreeNode 12 85 13 [1,9,7,0,0,5,3,11,0,4,2] [12] [] t175615 = true := by
  decide +kernel
def t175614 : CertTree := (.conflictDup 2 4 8 11)
theorem t175614_ok : checkTreeNode 12 85 13 [1,9,7,11,0,5,3,0,12,4,2] [] [] t175614 = true := by
  decide +kernel
def t175613 : CertTree := (.branch false t196005 [(4,t196006),(8,t196007)])
theorem t175613_ok : checkTreeNode 12 85 13 [1,9,7,11,0,5,3,12,0,4,2] [] [] t175613 = true := by
  dsimp only [t175613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196005_ok,t196006_ok,t196007_ok]
  decide +kernel
def t175612 : CertTree := (.conflictDup 0 3 4 6)
theorem t175612_ok : checkTreeNode 12 85 13 [1,9,7,11,12,5,3,0,0,4,2] [] [] t175612 = true := by
  decide +kernel
def t175611 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175611_ok : checkTreeNode 12 85 13 [1,9,7,11,0,5,3,0,0,4,2] [12] [] t175611 = true := by
  decide +kernel
def t141989 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141989_ok : checkTreeNode 12 85 12 [1,0,10,7,0,5,3,11,9,4,2] [] [] t141989 = true := by
  decide +kernel
def t141988 : CertTree := (.branch false t175657 [(1,t175658),(7,t175659)])
theorem t141988_ok : checkTreeNode 12 85 12 [1,0,10,7,11,5,3,0,9,4,2] [] [] t141988 = true := by
  dsimp only [t141988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175657_ok,t175658_ok,t175659_ok]
  decide +kernel
def t141987 : CertTree := (.advance 0 2 t175656)
theorem t141987_ok : checkTreeNode 12 85 12 [1,11,10,7,0,5,3,0,9,4,2] [] [] t141987 = true := by
  dsimp only [t141987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175656_ok]
  decide +kernel
def t141986 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141986_ok : checkTreeNode 12 85 12 [1,0,10,7,0,5,3,0,9,4,2] [11] [] t141986 = true := by
  decide +kernel
def t141985 : CertTree := (.branch false t175652 [(2,t175653),(4,t175654),(7,t175655)])
theorem t141985_ok : checkTreeNode 12 85 12 [1,10,0,7,0,5,3,0,9,4,2] [] [] t141985 = true := by
  dsimp only [t141985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175652_ok,t175653_ok,t175654_ok,t175655_ok]
  decide +kernel
def t141984 : CertTree := (.branch false t175648 [(2,t175649),(7,t175650),(8,t175651)])
theorem t141984_ok : checkTreeNode 12 85 12 [1,10,0,7,9,5,3,0,0,4,2] [] [] t141984 = true := by
  dsimp only [t141984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175648_ok,t175649_ok,t175650_ok,t175651_ok]
  decide +kernel
def t141983 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141983_ok : checkTreeNode 12 85 12 [1,0,9,7,0,5,3,10,11,4,2] [] [] t141983 = true := by
  decide +kernel
def t141982 : CertTree := (.conflictDup 3 5 5 8)
theorem t141982_ok : checkTreeNode 12 85 12 [1,0,9,7,11,5,3,10,0,4,2] [] [] t141982 = true := by
  decide +kernel
def t141981 : CertTree := (.advance 0 2 t175647)
theorem t141981_ok : checkTreeNode 12 85 12 [1,11,9,7,0,5,3,10,0,4,2] [] [] t141981 = true := by
  dsimp only [t141981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175647_ok]
  decide +kernel
def t141980 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141980_ok : checkTreeNode 12 85 12 [1,0,9,7,0,5,3,10,0,4,2] [11] [] t141980 = true := by
  decide +kernel
def t141979 : CertTree := (.branch false t175643 [(4,t175644),(7,t175645),(8,t175646)])
theorem t141979_ok : checkTreeNode 12 85 12 [1,10,9,7,0,5,3,0,0,4,2] [] [] t141979 = true := by
  dsimp only [t141979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175643_ok,t175644_ok,t175645_ok,t175646_ok]
  decide +kernel
def t141978 : CertTree := (.branch false t175639 [(2,t175640),(4,t175641),(7,t175642)])
theorem t141978_ok : checkTreeNode 12 85 12 [1,9,0,7,0,5,3,0,11,4,2] [] [] t141978 = true := by
  dsimp only [t141978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175639_ok,t175640_ok,t175641_ok,t175642_ok]
  decide +kernel
def t141977 : CertTree := (.branch false t175635 [(2,t175636),(4,t175637),(8,t175638)])
theorem t141977_ok : checkTreeNode 12 85 12 [1,9,0,7,0,5,3,11,0,4,2] [] [] t141977 = true := by
  dsimp only [t141977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175635_ok,t175636_ok,t175637_ok,t175638_ok]
  decide +kernel
def t141976 : CertTree := (.branch false t175631 [(2,t175632),(7,t175633),(8,t175634)])
theorem t141976_ok : checkTreeNode 12 85 12 [1,9,0,7,11,5,3,0,0,4,2] [] [] t141976 = true := by
  dsimp only [t141976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175631_ok,t175632_ok,t175633_ok,t175634_ok]
  decide +kernel
def t141975 : CertTree := (.branch false t175627 [(4,t175628),(7,t175629),(8,t175630)])
theorem t141975_ok : checkTreeNode 12 85 12 [1,9,11,7,0,5,3,0,0,4,2] [] [] t141975 = true := by
  dsimp only [t141975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175627_ok,t175628_ok,t175629_ok,t175630_ok]
  decide +kernel
def t141974 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141974_ok : checkTreeNode 12 85 12 [1,9,0,7,0,5,3,0,0,4,2] [11] [] t141974 = true := by
  decide +kernel
def t141973 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141973_ok : checkTreeNode 12 85 12 [1,0,7,10,0,5,3,11,9,4,2] [] [] t141973 = true := by
  decide +kernel
def t141972 : CertTree := (.branch false t175624 [(1,t175625),(7,t175626)])
theorem t141972_ok : checkTreeNode 12 85 12 [1,0,7,10,11,5,3,0,9,4,2] [] [] t141972 = true := by
  dsimp only [t141972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175624_ok,t175625_ok,t175626_ok]
  decide +kernel
def t141971 : CertTree := (.advance 0 2 t175623)
theorem t141971_ok : checkTreeNode 12 85 12 [1,11,7,10,0,5,3,0,9,4,2] [] [] t141971 = true := by
  dsimp only [t141971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175623_ok]
  decide +kernel
def t141970 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141970_ok : checkTreeNode 12 85 12 [1,0,7,10,0,5,3,0,9,4,2] [11] [] t141970 = true := by
  decide +kernel
def t141969 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141969_ok : checkTreeNode 12 85 12 [1,0,7,9,0,5,3,10,11,4,2] [] [] t141969 = true := by
  decide +kernel
def t141968 : CertTree := (.conflictDup 2 4 4 6)
theorem t141968_ok : checkTreeNode 12 85 12 [1,0,7,9,11,5,3,10,0,4,2] [] [] t141968 = true := by
  decide +kernel
def t141967 : CertTree := (.conflictDup 1 3 5 8)
theorem t141967_ok : checkTreeNode 12 85 12 [1,11,7,9,0,5,3,10,0,4,2] [] [] t141967 = true := by
  decide +kernel
def t141966 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141966_ok : checkTreeNode 12 85 12 [1,0,7,9,0,5,3,10,0,4,2] [11] [] t141966 = true := by
  decide +kernel
def t141965 : CertTree := (.conflictDup 4 6 8 10)
theorem t141965_ok : checkTreeNode 12 85 12 [1,0,7,9,10,5,3,0,11,4,2] [] [] t141965 = true := by
  decide +kernel
def t141964 : CertTree := (.conflictDup 3 5 5 8)
theorem t141964_ok : checkTreeNode 12 85 12 [1,0,7,9,10,5,3,11,0,4,2] [] [] t141964 = true := by
  decide +kernel
def t141963 : CertTree := (.conflictDup 1 3 4 7)
theorem t141963_ok : checkTreeNode 12 85 12 [1,11,7,9,10,5,3,0,0,4,2] [] [] t141963 = true := by
  decide +kernel
def t141962 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t141962_ok : checkTreeNode 12 85 12 [1,0,7,9,10,5,3,0,0,4,2] [11] [] t141962 = true := by
  decide +kernel
def t141961 : CertTree := (.branch false t175619 [(4,t175620),(7,t175621),(8,t175622)])
theorem t141961_ok : checkTreeNode 12 85 12 [1,10,7,9,0,5,3,0,0,4,2] [] [] t141961 = true := by
  dsimp only [t141961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175619_ok,t175620_ok,t175621_ok,t175622_ok]
  decide +kernel
def t141960 : CertTree := (.conflictDup 0 3 8 11)
theorem t141960_ok : checkTreeNode 12 85 12 [1,9,7,0,0,5,3,0,11,4,2] [] [] t141960 = true := by
  decide +kernel
def t141959 : CertTree := (.branch false t175615 [(3,t175616),(4,t175617),(8,t175618)])
theorem t141959_ok : checkTreeNode 12 85 12 [1,9,7,0,0,5,3,11,0,4,2] [] [] t141959 = true := by
  dsimp only [t141959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175615_ok,t175616_ok,t175617_ok,t175618_ok]
  decide +kernel
def t141958 : CertTree := (.conflictDup 1 3 4 6)
theorem t141958_ok : checkTreeNode 12 85 12 [1,9,7,0,11,5,3,0,0,4,2] [] [] t141958 = true := by
  decide +kernel
def t141957 : CertTree := (.branch false t175611 [(4,t175612),(7,t175613),(8,t175614)])
theorem t141957_ok : checkTreeNode 12 85 12 [1,9,7,11,0,5,3,0,0,4,2] [] [] t141957 = true := by
  dsimp only [t141957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175611_ok,t175612_ok,t175613_ok,t175614_ok]
  decide +kernel
def t141956 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t141956_ok : checkTreeNode 12 85 12 [1,9,7,0,0,5,3,0,0,4,2] [11] [] t141956 = true := by
  decide +kernel
def t103045 : CertTree := (.dual 16 [(1,p 0x2e5a0e2d0612828f1c83162882),(2,p 0x421010840a1082),(2,p 0x10840a1082)] [])
theorem t103045_ok : checkTreeNode 12 85 11 [1,0,9,0,7,5,3,0,10,4,2] [] [] t103045 = true := by
  decide +kernel
def t103044 : CertTree := (.dual 10000 [(357,p 0x5cb4a05a4e2d261292911c83162882),(1786,p 0x16948b10830e1882)] [])
theorem t103044_ok : checkTreeNode 12 85 11 [1,0,9,0,7,5,3,10,0,4,2] [] [] t103044 = true := by
  decide +kernel
def t103043 : CertTree := (.dual 10005 [(417,p 0x2eb96838b4184a0a21041e3882),(1250,p 0xba2420e21060e1882)] [])
theorem t103043_ok : checkTreeNode 12 85 11 [1,0,9,10,7,5,3,0,0,4,2] [] [] t103043 = true := by
  decide +kernel
def t103042 : CertTree := (.dual 3 [(1,p 0xba2420e2106162106)] [])
theorem t103042_ok : checkTreeNode 12 85 11 [1,10,9,0,7,5,3,0,0,4,2] [] [] t103042 = true := by
  decide +kernel
def t103041 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t103041_ok : checkTreeNode 12 85 11 [1,0,9,0,7,5,3,0,0,4,2] [10] [] t103041 = true := by
  decide +kernel
def t103040 : CertTree := (.conflictDup 6 8 8 10)
theorem t103040_ok : checkTreeNode 12 85 11 [1,0,0,7,0,5,3,10,9,4,2] [] [] t103040 = true := by
  decide +kernel
def t103039 : CertTree := (.conflictDup 4 6 8 11)
theorem t103039_ok : checkTreeNode 12 85 11 [1,0,0,7,10,5,3,0,9,4,2] [] [] t103039 = true := by
  decide +kernel
def t103038 : CertTree := (.branch false t141986 [(1,t141987),(4,t141988),(7,t141989)])
theorem t103038_ok : checkTreeNode 12 85 11 [1,0,10,7,0,5,3,0,9,4,2] [] [] t103038 = true := by
  dsimp only [t103038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141986_ok,t141987_ok,t141988_ok,t141989_ok]
  decide +kernel
def t103037 : CertTree := (.advance 0 2 t141985)
theorem t103037_ok : checkTreeNode 12 85 11 [1,10,0,7,0,5,3,0,9,4,2] [] [] t103037 = true := by
  dsimp only [t103037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141985_ok]
  decide +kernel
def t103036 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t103036_ok : checkTreeNode 12 85 11 [1,0,0,7,0,5,3,0,9,4,2] [10] [] t103036 = true := by
  decide +kernel
def t103035 : CertTree := (.conflictDup 3 5 8 11)
theorem t103035_ok : checkTreeNode 12 85 11 [1,0,0,7,9,5,3,0,10,4,2] [] [] t103035 = true := by
  decide +kernel
def t103034 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t103034_ok : checkTreeNode 12 85 11 [1,0,0,7,9,5,3,10,0,4,2] [] [] t103034 = true := by
  decide +kernel
def t103033 : CertTree := (.conflictDup 2 4 4 7)
theorem t103033_ok : checkTreeNode 12 85 11 [1,0,10,7,9,5,3,0,0,4,2] [] [] t103033 = true := by
  decide +kernel
def t103032 : CertTree := (.advance 0 2 t141984)
theorem t103032_ok : checkTreeNode 12 85 11 [1,10,0,7,9,5,3,0,0,4,2] [] [] t103032 = true := by
  dsimp only [t103032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141984_ok]
  decide +kernel
def t103031 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t103031_ok : checkTreeNode 12 85 11 [1,0,0,7,9,5,3,0,0,4,2] [10] [] t103031 = true := by
  decide +kernel
def t103030 : CertTree := (.conflictDup 2 4 8 11)
theorem t103030_ok : checkTreeNode 12 85 11 [1,0,9,7,0,5,3,0,10,4,2] [] [] t103030 = true := by
  decide +kernel
def t103029 : CertTree := (.branch false t141980 [(1,t141981),(4,t141982),(8,t141983)])
theorem t103029_ok : checkTreeNode 12 85 11 [1,0,9,7,0,5,3,10,0,4,2] [] [] t103029 = true := by
  dsimp only [t103029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141980_ok,t141981_ok,t141982_ok,t141983_ok]
  decide +kernel
def t103028 : CertTree := (.dual 10005 [(417,p 0x2eb96838b4184a0a21041e3882),(1250,p 0xba2420e21060e1882)] [])
theorem t103028_ok : checkTreeNode 12 85 11 [1,0,9,7,10,5,3,0,0,4,2] [] [] t103028 = true := by
  decide +kernel
def t103027 : CertTree := (.advance 0 2 t141979)
theorem t103027_ok : checkTreeNode 12 85 11 [1,10,9,7,0,5,3,0,0,4,2] [] [] t103027 = true := by
  dsimp only [t103027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141979_ok]
  decide +kernel
def t103026 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t103026_ok : checkTreeNode 12 85 11 [1,0,9,7,0,5,3,0,0,4,2] [10] [] t103026 = true := by
  decide +kernel
def t103025 : CertTree := (.branch false t141974 [(2,t141975),(4,t141976),(7,t141977),(8,t141978)])
theorem t103025_ok : checkTreeNode 12 85 11 [1,9,0,7,0,5,3,0,0,4,2] [] [] t103025 = true := by
  dsimp only [t103025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141974_ok,t141975_ok,t141976_ok,t141977_ok,t141978_ok]
  decide +kernel
def t103024 : CertTree := (.conflictDup 6 8 8 10)
theorem t103024_ok : checkTreeNode 12 85 11 [1,0,7,0,0,5,3,10,9,4,2] [] [] t103024 = true := by
  decide +kernel
def t103023 : CertTree := (.conflictDup 4 6 8 11)
theorem t103023_ok : checkTreeNode 12 85 11 [1,0,7,0,10,5,3,0,9,4,2] [] [] t103023 = true := by
  decide +kernel
def t103022 : CertTree := (.branch false t141970 [(1,t141971),(4,t141972),(7,t141973)])
theorem t103022_ok : checkTreeNode 12 85 11 [1,0,7,10,0,5,3,0,9,4,2] [] [] t103022 = true := by
  dsimp only [t103022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141970_ok,t141971_ok,t141972_ok,t141973_ok]
  decide +kernel
def t103021 : CertTree := (.dual 2 [(1,p 0x44841c6922106)] [])
theorem t103021_ok : checkTreeNode 12 85 11 [1,10,7,0,0,5,3,0,9,4,2] [] [] t103021 = true := by
  decide +kernel
def t103020 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t103020_ok : checkTreeNode 12 85 11 [1,0,7,0,0,5,3,0,9,4,2] [10] [] t103020 = true := by
  decide +kernel
def t103019 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t103019_ok : checkTreeNode 12 85 11 [1,0,7,0,0,5,3,9,10,4,2] [] [] t103019 = true := by
  decide +kernel
def t103018 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t103018_ok : checkTreeNode 12 85 11 [1,0,7,0,10,5,3,9,0,4,2] [] [] t103018 = true := by
  decide +kernel
def t103017 : CertTree := (.conflictDup 2 4 5 8)
theorem t103017_ok : checkTreeNode 12 85 11 [1,0,7,10,0,5,3,9,0,4,2] [] [] t103017 = true := by
  decide +kernel
def t103016 : CertTree := (.conflictDup 1 3 5 8)
theorem t103016_ok : checkTreeNode 12 85 11 [1,10,7,0,0,5,3,9,0,4,2] [] [] t103016 = true := by
  decide +kernel
def t103015 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t103015_ok : checkTreeNode 12 85 11 [1,0,7,0,0,5,3,9,0,4,2] [10] [] t103015 = true := by
  decide +kernel
def t103014 : CertTree := (.conflictDup 4 6 8 10)
theorem t103014_ok : checkTreeNode 12 85 11 [1,0,7,0,9,5,3,0,10,4,2] [] [] t103014 = true := by
  decide +kernel
def t103013 : CertTree := (.dual 10000 [(357,p 0x5cb4a05a4e2d261292911c83162882),(1786,p 0x16948b10830e1882)] [])
theorem t103013_ok : checkTreeNode 12 85 11 [1,0,7,0,9,5,3,10,0,4,2] [] [] t103013 = true := by
  decide +kernel
def t103012 : CertTree := (.conflictDup 2 4 4 7)
theorem t103012_ok : checkTreeNode 12 85 11 [1,0,7,10,9,5,3,0,0,4,2] [] [] t103012 = true := by
  decide +kernel
def t103011 : CertTree := (.conflictDup 1 3 4 7)
theorem t103011_ok : checkTreeNode 12 85 11 [1,10,7,0,9,5,3,0,0,4,2] [] [] t103011 = true := by
  decide +kernel
def t103010 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t103010_ok : checkTreeNode 12 85 11 [1,0,7,0,9,5,3,0,0,4,2] [10] [] t103010 = true := by
  decide +kernel
def t103009 : CertTree := (.conflictDup 2 4 8 11)
theorem t103009_ok : checkTreeNode 12 85 11 [1,0,7,9,0,5,3,0,10,4,2] [] [] t103009 = true := by
  decide +kernel
def t103008 : CertTree := (.branch false t141966 [(1,t141967),(4,t141968),(8,t141969)])
theorem t103008_ok : checkTreeNode 12 85 11 [1,0,7,9,0,5,3,10,0,4,2] [] [] t103008 = true := by
  dsimp only [t103008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141966_ok,t141967_ok,t141968_ok,t141969_ok]
  decide +kernel
def t103007 : CertTree := (.branch false t141962 [(1,t141963),(7,t141964),(8,t141965)])
theorem t103007_ok : checkTreeNode 12 85 11 [1,0,7,9,10,5,3,0,0,4,2] [] [] t103007 = true := by
  dsimp only [t103007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141962_ok,t141963_ok,t141964_ok,t141965_ok]
  decide +kernel
def t103006 : CertTree := (.advance 0 2 t141961)
theorem t103006_ok : checkTreeNode 12 85 11 [1,10,7,9,0,5,3,0,0,4,2] [] [] t103006 = true := by
  dsimp only [t103006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141961_ok]
  decide +kernel
def t103005 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t103005_ok : checkTreeNode 12 85 11 [1,0,7,9,0,5,3,0,0,4,2] [10] [] t103005 = true := by
  decide +kernel
def t103004 : CertTree := (.branch false t141956 [(3,t141957),(4,t141958),(7,t141959),(8,t141960)])
theorem t103004_ok : checkTreeNode 12 85 11 [1,9,7,0,0,5,3,0,0,4,2] [] [] t103004 = true := by
  dsimp only [t103004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141956_ok,t141957_ok,t141958_ok,t141959_ok,t141960_ok]
  decide +kernel
def t65108 : CertTree := (.conflictDup 4 7 8 11)
theorem t65108_ok : checkTreeNode 12 85 10 [1,0,0,0,7,5,3,0,9,4,2] [] [] t65108 = true := by
  decide +kernel
def t65107 : CertTree := (.conflictDup 4 6 6 8)
theorem t65107_ok : checkTreeNode 12 85 10 [1,0,0,0,7,5,3,9,0,4,2] [] [] t65107 = true := by
  decide +kernel
def t65106 : CertTree := (.dual 10001 [(250,p 0xbae5a0e2d0616828941079e3882),(1417,p 0x2e890838841848e1882),(583,p 0x1744841c38a1082),(83,p 0x21080a1082)] [])
theorem t65106_ok : checkTreeNode 12 85 10 [1,0,0,9,7,5,3,0,0,4,2] [] [] t65106 = true := by
  decide +kernel
def t65105 : CertTree := (.branch false t103041 [(1,t103042),(3,t103043),(7,t103044),(8,t103045)])
theorem t65105_ok : checkTreeNode 12 85 10 [1,0,9,0,7,5,3,0,0,4,2] [] [] t65105 = true := by
  dsimp only [t65105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103041_ok,t103042_ok,t103043_ok,t103044_ok,t103045_ok]
  decide +kernel
def t65104 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t65104_ok : checkTreeNode 12 85 10 [1,9,0,0,7,5,3,0,0,4,2] [] [] t65104 = true := by
  decide +kernel
def t65103 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t65103_ok : checkTreeNode 12 85 10 [1,0,0,0,7,5,3,0,0,4,2] [9] [] t65103 = true := by
  decide +kernel
def t65102 : CertTree := (.branch false t103036 [(1,t103037),(2,t103038),(4,t103039),(7,t103040)])
theorem t65102_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,3,0,9,4,2] [] [] t65102 = true := by
  dsimp only [t65102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103036_ok,t103037_ok,t103038_ok,t103039_ok,t103040_ok]
  decide +kernel
def t65101 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829079a3082),(625,p 0xb96940b49c5a4c4482907922082),(1667,p 0x38a1082)] [])
theorem t65101_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,3,9,0,4,2] [] [] t65101 = true := by
  decide +kernel
def t65100 : CertTree := (.branch false t103031 [(1,t103032),(2,t103033),(7,t103034),(8,t103035)])
theorem t65100_ok : checkTreeNode 12 85 10 [1,0,0,7,9,5,3,0,0,4,2] [] [] t65100 = true := by
  dsimp only [t65100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103031_ok,t103032_ok,t103033_ok,t103034_ok,t103035_ok]
  decide +kernel
def t65099 : CertTree := (.branch false t103026 [(1,t103027),(4,t103028),(7,t103029),(8,t103030)])
theorem t65099_ok : checkTreeNode 12 85 10 [1,0,9,7,0,5,3,0,0,4,2] [] [] t65099 = true := by
  dsimp only [t65099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103026_ok,t103027_ok,t103028_ok,t103029_ok,t103030_ok]
  decide +kernel
def t65098 : CertTree := (.advance 0 2 t103025)
theorem t65098_ok : checkTreeNode 12 85 10 [1,9,0,7,0,5,3,0,0,4,2] [] [] t65098 = true := by
  dsimp only [t65098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103025_ok]
  decide +kernel
def t65097 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t65097_ok : checkTreeNode 12 85 10 [1,0,0,7,0,5,3,0,0,4,2] [9] [] t65097 = true := by
  decide +kernel
def t65096 : CertTree := (.branch false t103020 [(1,t103021),(3,t103022),(4,t103023),(7,t103024)])
theorem t65096_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,3,0,9,4,2] [] [] t65096 = true := by
  dsimp only [t65096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103020_ok,t103021_ok,t103022_ok,t103023_ok,t103024_ok]
  decide +kernel
def t65095 : CertTree := (.branch false t103015 [(1,t103016),(3,t103017),(4,t103018),(8,t103019)])
theorem t65095_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,3,9,0,4,2] [] [] t65095 = true := by
  dsimp only [t65095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103015_ok,t103016_ok,t103017_ok,t103018_ok,t103019_ok]
  decide +kernel
def t65094 : CertTree := (.branch false t103010 [(1,t103011),(3,t103012),(7,t103013),(8,t103014)])
theorem t65094_ok : checkTreeNode 12 85 10 [1,0,7,0,9,5,3,0,0,4,2] [] [] t65094 = true := by
  dsimp only [t65094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103010_ok,t103011_ok,t103012_ok,t103013_ok,t103014_ok]
  decide +kernel
def t65093 : CertTree := (.branch false t103005 [(1,t103006),(4,t103007),(7,t103008),(8,t103009)])
theorem t65093_ok : checkTreeNode 12 85 10 [1,0,7,9,0,5,3,0,0,4,2] [] [] t65093 = true := by
  dsimp only [t65093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103005_ok,t103006_ok,t103007_ok,t103008_ok,t103009_ok]
  decide +kernel
def t65092 : CertTree := (.advance 0 2 t103004)
theorem t65092_ok : checkTreeNode 12 85 10 [1,9,7,0,0,5,3,0,0,4,2] [] [] t65092 = true := by
  dsimp only [t65092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103004_ok]
  decide +kernel
def t65091 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t65091_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,3,0,0,4,2] [9] [] t65091 = true := by
  decide +kernel
def t34868 : CertTree := (.branch false t65103 [(1,t65104),(2,t65105),(3,t65106),(7,t65107),(8,t65108)])
theorem t34868_ok : checkTreeNode 12 85 9 [1,0,0,0,7,5,3,0,0,4,2] [] [] t34868 = true := by
  dsimp only [t34868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65103_ok,t65104_ok,t65105_ok,t65106_ok,t65107_ok,t65108_ok]
  decide +kernel
def t34867 : CertTree := (.branch false t65097 [(1,t65098),(2,t65099),(4,t65100),(7,t65101),(8,t65102)])
theorem t34867_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,3,0,0,4,2] [] [] t34867 = true := by
  dsimp only [t34867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65097_ok,t65098_ok,t65099_ok,t65100_ok,t65101_ok,t65102_ok]
  decide +kernel
def t34866 : CertTree := (.branch false t65091 [(1,t65092),(3,t65093),(4,t65094),(7,t65095),(8,t65096)])
theorem t34866_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,3,0,0,4,2] [] [] t34866 = true := by
  dsimp only [t34866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65091_ok,t65092_ok,t65093_ok,t65094_ok,t65095_ok,t65096_ok]
  decide +kernel
def t17641 : CertTree := (.dual 9998 [(833,p 0xb96838b41879e6922082),(834,p 0x69238a1082),(1666,p 0x59238a1082)] [])
theorem t17641_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,3,0,7,4,2] [] [] t17641 = true := by
  decide +kernel
def t17640 : CertTree := (.dual 10000 [(455,p 0x172d2816938a49889e6922082),(454,p 0x172d2816938a49889e5922082),(2273,p 0x59238a1082)] [])
theorem t17640_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,3,7,0,4,2] [] [] t17640 = true := by
  decide +kernel
def t17639 : CertTree := (.advance 5 7 t34868)
theorem t17639_ok : checkTreeNode 12 85 8 [1,0,0,0,7,5,3,0,0,4,2] [] [] t17639 = true := by
  dsimp only [t17639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34868_ok]
  decide +kernel
def t17638 : CertTree := (.advance 5 7 t34867)
theorem t17638_ok : checkTreeNode 12 85 8 [1,0,0,7,0,5,3,0,0,4,2] [] [] t17638 = true := by
  dsimp only [t17638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34867_ok]
  decide +kernel
def t17637 : CertTree := (.advance 5 7 t34866)
theorem t17637_ok : checkTreeNode 12 85 8 [1,0,7,0,0,5,3,0,0,4,2] [] [] t17637 = true := by
  dsimp only [t17637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34866_ok]
  decide +kernel
def t17636 : CertTree := (.conflictDup 0 2 5 7)
theorem t17636_ok : checkTreeNode 12 85 8 [1,7,0,0,0,5,3,0,0,4,2] [] [] t17636 = true := by
  decide +kernel
def t17635 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t17635_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,3,0,0,4,2] [7] [] t17635 = true := by
  decide +kernel
def t8234 : CertTree := (.branch false t17635 [(1,t17636),(2,t17637),(3,t17638),(4,t17639),(7,t17640),(8,t17641)])
theorem t8234_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,0,0,4,2] [] [] t8234 = true := by
  dsimp only [t8234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17635_ok,t17636_ok,t17637_ok,t17638_ok,t17639_ok,t17640_ok,t17641_ok]
  decide +kernel
def t3121 : CertTree := (.advance 9 11 t8234)
theorem t3121_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,3,0,0,4,2] [] [] t3121 = true := by
  dsimp only [t3121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8234_ok]
  decide +kernel
end Pure12L85
