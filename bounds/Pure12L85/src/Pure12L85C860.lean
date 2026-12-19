import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206897 : CertTree := (.conflictDup 3 6 7 11)
theorem t206897_ok : checkTreeNode 12 85 15 [1,8,0,6,14,7,4,12,10,3,2] [] [] t206897 = true := by
  decide +kernel
def t206896 : CertTree := (.conflictDup 1 3 7 9)
theorem t206896_ok : checkTreeNode 12 85 15 [1,8,14,6,0,7,4,12,10,3,2] [] [] t206896 = true := by
  decide +kernel
def t206895 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206895_ok : checkTreeNode 12 85 15 [1,8,0,6,0,7,4,12,10,3,2] [14] [] t206895 = true := by
  decide +kernel
def t206894 : CertTree := (.conflictDup 3 7 7 11)
theorem t206894_ok : checkTreeNode 12 85 15 [1,8,0,6,12,7,4,14,10,3,2] [] [] t206894 = true := by
  decide +kernel
def t206893 : CertTree := (.conflictDup 0 3 4 7)
theorem t206893_ok : checkTreeNode 12 85 15 [1,8,14,6,12,7,4,0,10,3,2] [] [] t206893 = true := by
  decide +kernel
def t206892 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206892_ok : checkTreeNode 12 85 15 [1,8,0,6,12,7,4,0,10,3,2] [14] [] t206892 = true := by
  decide +kernel
def t206891 : CertTree := (.conflictDup 0 4 7 10)
theorem t206891_ok : checkTreeNode 12 85 15 [1,8,12,6,0,7,4,14,10,3,2] [] [] t206891 = true := by
  decide +kernel
def t206890 : CertTree := (.conflictDup 0 3 4 6)
theorem t206890_ok : checkTreeNode 12 85 15 [1,8,12,6,14,7,4,0,10,3,2] [] [] t206890 = true := by
  decide +kernel
def t206889 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206889_ok : checkTreeNode 12 85 15 [1,8,12,6,0,7,4,0,10,3,2] [14] [] t206889 = true := by
  decide +kernel
def t206888 : CertTree := (.conflictDup 4 7 7 9)
theorem t206888_ok : checkTreeNode 12 85 15 [1,9,0,6,7,11,4,8,14,3,2] [] [] t206888 = true := by
  decide +kernel
def t206887 : CertTree := (.conflictDup 1 3 5 8)
theorem t206887_ok : checkTreeNode 12 85 15 [1,9,14,6,7,11,4,8,0,3,2] [] [] t206887 = true := by
  decide +kernel
def t206886 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206886_ok : checkTreeNode 12 85 15 [1,9,0,6,7,11,4,8,0,3,2] [14] [] t206886 = true := by
  decide +kernel
def t206885 : CertTree := (.conflictDup 2 4 8 10)
theorem t206885_ok : checkTreeNode 12 85 15 [1,9,11,6,7,0,4,8,14,3,2] [] [] t206885 = true := by
  decide +kernel
def t206884 : CertTree := (.conflictDup 1 4 5 8)
theorem t206884_ok : checkTreeNode 12 85 15 [1,9,11,6,7,14,4,8,0,3,2] [] [] t206884 = true := by
  decide +kernel
def t206883 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206883_ok : checkTreeNode 12 85 15 [1,9,11,6,7,0,4,8,0,3,2] [14] [] t206883 = true := by
  decide +kernel
def t206882 : CertTree := (.conflictDup 1 3 8 10)
theorem t206882_ok : checkTreeNode 12 85 15 [1,10,7,6,9,0,4,8,14,3,2] [] [] t206882 = true := by
  decide +kernel
def t206881 : CertTree := (.conflictDup 0 3 5 7)
theorem t206881_ok : checkTreeNode 12 85 15 [1,10,7,6,9,14,4,8,0,3,2] [] [] t206881 = true := by
  decide +kernel
def t206880 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206880_ok : checkTreeNode 12 85 15 [1,10,7,6,9,0,4,8,0,3,2] [14] [] t206880 = true := by
  decide +kernel
def t198095 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t198095_ok : checkTreeNode 12 85 14 [1,9,0,6,0,7,4,8,13,3,2] [] [] t198095 = true := by
  decide +kernel
def t198094 : CertTree := (.conflictDup 3 5 5 8)
theorem t198094_ok : checkTreeNode 12 85 14 [1,9,0,6,13,7,4,8,0,3,2] [] [] t198094 = true := by
  decide +kernel
def t198093 : CertTree := (.conflictDup 2 4 5 8)
theorem t198093_ok : checkTreeNode 12 85 14 [1,9,13,6,0,7,4,8,0,3,2] [] [] t198093 = true := by
  decide +kernel
def t198092 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t198092_ok : checkTreeNode 12 85 14 [1,9,0,6,0,7,4,8,0,3,2] [13] [] t198092 = true := by
  decide +kernel
def t198091 : CertTree := (.conflictDup 6 8 8 10)
theorem t198091_ok : checkTreeNode 12 85 14 [1,9,0,6,8,7,4,12,13,3,2] [] [] t198091 = true := by
  decide +kernel
def t198090 : CertTree := (.conflictDup 0 3 5 8)
theorem t198090_ok : checkTreeNode 12 85 14 [1,9,13,6,8,7,4,12,0,3,2] [] [] t198090 = true := by
  decide +kernel
def t198089 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198089_ok : checkTreeNode 12 85 14 [1,9,0,6,8,7,4,12,0,3,2] [13] [] t198089 = true := by
  decide +kernel
def t198088 : CertTree := (.branch false t206895 [(2,t206896),(4,t206897)])
theorem t198088_ok : checkTreeNode 12 85 14 [1,8,0,6,0,7,4,12,10,3,2] [] [] t198088 = true := by
  dsimp only [t198088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206895_ok,t206896_ok,t206897_ok]
  decide +kernel
def t198087 : CertTree := (.branch false t206892 [(2,t206893),(7,t206894)])
theorem t198087_ok : checkTreeNode 12 85 14 [1,8,0,6,12,7,4,0,10,3,2] [] [] t198087 = true := by
  dsimp only [t198087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206892_ok,t206893_ok,t206894_ok]
  decide +kernel
def t198086 : CertTree := (.branch false t206889 [(4,t206890),(7,t206891)])
theorem t198086_ok : checkTreeNode 12 85 14 [1,8,12,6,0,7,4,0,10,3,2] [] [] t198086 = true := by
  dsimp only [t198086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206889_ok,t206890_ok,t206891_ok]
  decide +kernel
def t198085 : CertTree := (.conflictDup 3 6 6 9)
theorem t198085_ok : checkTreeNode 12 85 14 [1,8,0,6,13,7,4,10,12,3,2] [] [] t198085 = true := by
  decide +kernel
def t198084 : CertTree := (.conflictDup 1 4 7 11)
theorem t198084_ok : checkTreeNode 12 85 14 [1,8,13,6,0,7,4,10,12,3,2] [] [] t198084 = true := by
  decide +kernel
def t198083 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198083_ok : checkTreeNode 12 85 14 [1,8,0,6,0,7,4,10,12,3,2] [13] [] t198083 = true := by
  decide +kernel
def t198082 : CertTree := (.conflictDup 3 5 8 11)
theorem t198082_ok : checkTreeNode 12 85 14 [1,8,0,6,12,7,4,10,13,3,2] [] [] t198082 = true := by
  decide +kernel
def t198081 : CertTree := (.conflictDup 1 3 5 8)
theorem t198081_ok : checkTreeNode 12 85 14 [1,8,13,6,12,7,4,10,0,3,2] [] [] t198081 = true := by
  decide +kernel
def t198080 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198080_ok : checkTreeNode 12 85 14 [1,8,0,6,12,7,4,10,0,3,2] [13] [] t198080 = true := by
  decide +kernel
def t198079 : CertTree := (.conflictDup 6 8 8 11)
theorem t198079_ok : checkTreeNode 12 85 14 [1,8,10,6,0,7,4,13,12,3,2] [] [] t198079 = true := by
  decide +kernel
def t198078 : CertTree := (.conflictDup 1 4 4 7)
theorem t198078_ok : checkTreeNode 12 85 14 [1,8,10,6,13,7,4,0,12,3,2] [] [] t198078 = true := by
  decide +kernel
def t198077 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t198077_ok : checkTreeNode 12 85 14 [1,8,10,6,0,7,4,0,12,3,2] [13] [] t198077 = true := by
  decide +kernel
def t198076 : CertTree := (.branch false t206886 [(2,t206887),(8,t206888)])
theorem t198076_ok : checkTreeNode 12 85 14 [1,9,0,6,7,11,4,8,0,3,2] [] [] t198076 = true := by
  dsimp only [t198076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206886_ok,t206887_ok,t206888_ok]
  decide +kernel
def t198075 : CertTree := (.branch false t206883 [(5,t206884),(8,t206885)])
theorem t198075_ok : checkTreeNode 12 85 14 [1,9,11,6,7,0,4,8,0,3,2] [] [] t198075 = true := by
  dsimp only [t198075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206883_ok,t206884_ok,t206885_ok]
  decide +kernel
def t198074 : CertTree := (.branch false t206880 [(5,t206881),(8,t206882)])
theorem t198074_ok : checkTreeNode 12 85 14 [1,10,7,6,9,0,4,8,0,3,2] [] [] t198074 = true := by
  dsimp only [t198074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206880_ok,t206881_ok,t206882_ok]
  decide +kernel
def t198073 : CertTree := (.conflictDup 4 6 7 10)
theorem t198073_ok : checkTreeNode 12 85 14 [1,7,0,6,10,13,4,11,9,3,2] [] [] t198073 = true := by
  decide +kernel
def t198072 : CertTree := (.conflictDup 1 3 7 9)
theorem t198072_ok : checkTreeNode 12 85 14 [1,7,13,6,10,0,4,11,9,3,2] [] [] t198072 = true := by
  decide +kernel
def t198071 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198071_ok : checkTreeNode 12 85 14 [1,7,0,6,10,0,4,11,9,3,2] [13] [] t198071 = true := by
  decide +kernel
def t198070 : CertTree := (.conflictDup 3 6 7 11)
theorem t198070_ok : checkTreeNode 12 85 14 [1,7,0,6,10,11,4,13,9,3,2] [] [] t198070 = true := by
  decide +kernel
def t198069 : CertTree := (.conflictDup 0 3 4 6)
theorem t198069_ok : checkTreeNode 12 85 14 [1,7,13,6,10,11,4,0,9,3,2] [] [] t198069 = true := by
  decide +kernel
def t198068 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198068_ok : checkTreeNode 12 85 14 [1,7,0,6,10,11,4,0,9,3,2] [13] [] t198068 = true := by
  decide +kernel
def t198067 : CertTree := (.conflictDup 2 5 7 11)
theorem t198067_ok : checkTreeNode 12 85 14 [1,7,11,6,10,0,4,13,9,3,2] [] [] t198067 = true := by
  decide +kernel
def t198066 : CertTree := (.conflictDup 2 4 5 7)
theorem t198066_ok : checkTreeNode 12 85 14 [1,7,11,6,10,13,4,0,9,3,2] [] [] t198066 = true := by
  decide +kernel
def t198065 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t198065_ok : checkTreeNode 12 85 14 [1,7,11,6,10,0,4,0,9,3,2] [13] [] t198065 = true := by
  decide +kernel
def t178738 : CertTree := (.branch false t198092 [(2,t198093),(4,t198094),(8,t198095)])
theorem t178738_ok : checkTreeNode 12 85 13 [1,9,0,6,0,7,4,8,0,3,2] [] [] t178738 = true := by
  dsimp only [t178738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198092_ok,t198093_ok,t198094_ok,t198095_ok]
  decide +kernel
def t178737 : CertTree := (.conflictDup 4 6 8 10)
theorem t178737_ok : checkTreeNode 12 85 13 [1,9,0,6,8,7,4,0,12,3,2] [] [] t178737 = true := by
  decide +kernel
def t178736 : CertTree := (.branch false t198089 [(2,t198090),(8,t198091)])
theorem t178736_ok : checkTreeNode 12 85 13 [1,9,0,6,8,7,4,12,0,3,2] [] [] t178736 = true := by
  dsimp only [t178736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198089_ok,t198090_ok,t198091_ok]
  decide +kernel
def t178735 : CertTree := (.conflictDup 1 3 3 6)
theorem t178735_ok : checkTreeNode 12 85 13 [1,9,12,6,8,7,4,0,0,3,2] [] [] t178735 = true := by
  decide +kernel
def t178734 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178734_ok : checkTreeNode 12 85 13 [1,9,0,6,8,7,4,0,0,3,2] [12] [] t178734 = true := by
  decide +kernel
def t178733 : CertTree := (.conflictDup 1 3 8 11)
theorem t178733_ok : checkTreeNode 12 85 13 [1,9,8,6,0,7,4,0,12,3,2] [] [] t178733 = true := by
  decide +kernel
def t178732 : CertTree := (.conflictDup 1 4 5 8)
theorem t178732_ok : checkTreeNode 12 85 13 [1,9,8,6,0,7,4,12,0,3,2] [] [] t178732 = true := by
  decide +kernel
def t178731 : CertTree := (.conflictDup 1 4 4 7)
theorem t178731_ok : checkTreeNode 12 85 13 [1,9,8,6,12,7,4,0,0,3,2] [] [] t178731 = true := by
  decide +kernel
def t178730 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178730_ok : checkTreeNode 12 85 13 [1,9,8,6,0,7,4,0,0,3,2] [12] [] t178730 = true := by
  decide +kernel
def t178729 : CertTree := (.advance 8 10 t198088)
theorem t178729_ok : checkTreeNode 12 85 13 [1,8,0,6,0,7,4,12,10,3,2] [] [] t178729 = true := by
  dsimp only [t178729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198088_ok]
  decide +kernel
def t178728 : CertTree := (.advance 8 10 t198087)
theorem t178728_ok : checkTreeNode 12 85 13 [1,8,0,6,12,7,4,0,10,3,2] [] [] t178728 = true := by
  dsimp only [t178728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198087_ok]
  decide +kernel
def t178727 : CertTree := (.advance 8 10 t198086)
theorem t178727_ok : checkTreeNode 12 85 13 [1,8,12,6,0,7,4,0,10,3,2] [] [] t178727 = true := by
  dsimp only [t178727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198086_ok]
  decide +kernel
def t178726 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t178726_ok : checkTreeNode 12 85 13 [1,8,0,6,0,7,4,0,10,3,2] [12] [] t178726 = true := by
  decide +kernel
def t178725 : CertTree := (.branch false t198083 [(2,t198084),(4,t198085)])
theorem t178725_ok : checkTreeNode 12 85 13 [1,8,0,6,0,7,4,10,12,3,2] [] [] t178725 = true := by
  dsimp only [t178725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198083_ok,t198084_ok,t198085_ok]
  decide +kernel
def t178724 : CertTree := (.branch false t198080 [(2,t198081),(8,t198082)])
theorem t178724_ok : checkTreeNode 12 85 13 [1,8,0,6,12,7,4,10,0,3,2] [] [] t178724 = true := by
  dsimp only [t178724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198080_ok,t198081_ok,t198082_ok]
  decide +kernel
def t178723 : CertTree := (.conflictDup 0 3 5 8)
theorem t178723_ok : checkTreeNode 12 85 13 [1,8,12,6,0,7,4,10,0,3,2] [] [] t178723 = true := by
  decide +kernel
def t178722 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178722_ok : checkTreeNode 12 85 13 [1,8,0,6,0,7,4,10,0,3,2] [12] [] t178722 = true := by
  decide +kernel
def t178721 : CertTree := (.conflictDup 4 6 8 11)
theorem t178721_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,4,0,12,3,2] [] [] t178721 = true := by
  decide +kernel
def t178720 : CertTree := (.conflictDup 3 5 6 8)
theorem t178720_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,4,12,0,3,2] [] [] t178720 = true := by
  decide +kernel
def t178719 : CertTree := (.conflictDup 0 3 4 7)
theorem t178719_ok : checkTreeNode 12 85 13 [1,8,12,6,10,7,4,0,0,3,2] [] [] t178719 = true := by
  decide +kernel
def t178718 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178718_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,4,0,0,3,2] [12] [] t178718 = true := by
  decide +kernel
def t178717 : CertTree := (.branch false t198077 [(4,t198078),(7,t198079)])
theorem t178717_ok : checkTreeNode 12 85 13 [1,8,10,6,0,7,4,0,12,3,2] [] [] t178717 = true := by
  dsimp only [t178717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198077_ok,t198078_ok,t198079_ok]
  decide +kernel
def t178716 : CertTree := (.conflictDup 2 4 6 8)
theorem t178716_ok : checkTreeNode 12 85 13 [1,8,10,6,0,7,4,12,0,3,2] [] [] t178716 = true := by
  decide +kernel
def t178715 : CertTree := (.conflictDup 0 3 4 6)
theorem t178715_ok : checkTreeNode 12 85 13 [1,8,10,6,12,7,4,0,0,3,2] [] [] t178715 = true := by
  decide +kernel
def t178714 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178714_ok : checkTreeNode 12 85 13 [1,8,10,6,0,7,4,0,0,3,2] [12] [] t178714 = true := by
  decide +kernel
def t178713 : CertTree := (.advance 3 5 t198076)
theorem t178713_ok : checkTreeNode 12 85 13 [1,9,0,6,7,11,4,8,0,3,2] [] [] t178713 = true := by
  dsimp only [t178713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198076_ok]
  decide +kernel
def t178712 : CertTree := (.advance 3 5 t198075)
theorem t178712_ok : checkTreeNode 12 85 13 [1,9,11,6,7,0,4,8,0,3,2] [] [] t178712 = true := by
  dsimp only [t178712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198075_ok]
  decide +kernel
def t178711 : CertTree := (.conflictDup 1 3 8 11)
theorem t178711_ok : checkTreeNode 12 85 13 [1,9,8,6,7,0,4,11,12,3,2] [] [] t178711 = true := by
  decide +kernel
def t178710 : CertTree := (.conflictDup 1 4 4 7)
theorem t178710_ok : checkTreeNode 12 85 13 [1,9,8,6,7,12,4,11,0,3,2] [] [] t178710 = true := by
  decide +kernel
def t178709 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178709_ok : checkTreeNode 12 85 13 [1,9,8,6,7,0,4,11,0,3,2] [12] [] t178709 = true := by
  decide +kernel
def t178708 : CertTree := (.conflictDup 5 7 8 10)
theorem t178708_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,4,10,12,3,2] [] [] t178708 = true := by
  decide +kernel
def t178707 : CertTree := (.conflictDup 2 5 5 8)
theorem t178707_ok : checkTreeNode 12 85 13 [1,8,12,6,7,11,4,10,0,3,2] [] [] t178707 = true := by
  decide +kernel
def t178706 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178706_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,4,10,0,3,2] [12] [] t178706 = true := by
  decide +kernel
def t178705 : CertTree := (.conflictDup 2 4 8 11)
theorem t178705_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,4,10,12,3,2] [] [] t178705 = true := by
  decide +kernel
def t178704 : CertTree := (.conflictDup 0 4 5 8)
theorem t178704_ok : checkTreeNode 12 85 13 [1,8,11,6,7,12,4,10,0,3,2] [] [] t178704 = true := by
  decide +kernel
def t178703 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178703_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,4,10,0,3,2] [12] [] t178703 = true := by
  decide +kernel
def t178702 : CertTree := (.conflictDup 4 6 8 11)
theorem t178702_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,4,11,12,3,2] [] [] t178702 = true := by
  decide +kernel
def t178701 : CertTree := (.conflictDup 2 5 5 8)
theorem t178701_ok : checkTreeNode 12 85 13 [1,8,12,6,7,10,4,11,0,3,2] [] [] t178701 = true := by
  decide +kernel
def t178700 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178700_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,4,11,0,3,2] [12] [] t178700 = true := by
  decide +kernel
def t178699 : CertTree := (.conflictDup 6 8 8 10)
theorem t178699_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,4,11,12,3,2] [] [] t178699 = true := by
  decide +kernel
def t178698 : CertTree := (.conflictDup 2 4 5 7)
theorem t178698_ok : checkTreeNode 12 85 13 [1,8,10,6,7,12,4,11,0,3,2] [] [] t178698 = true := by
  decide +kernel
def t178697 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178697_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,4,11,0,3,2] [12] [] t178697 = true := by
  decide +kernel
def t178696 : CertTree := (.advance 2 4 t198074)
theorem t178696_ok : checkTreeNode 12 85 13 [1,10,7,6,9,0,4,8,0,3,2] [] [] t178696 = true := by
  dsimp only [t178696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198074_ok]
  decide +kernel
def t178695 : CertTree := (.conflictDup 0 3 8 11)
theorem t178695_ok : checkTreeNode 12 85 13 [1,9,7,6,8,0,4,11,12,3,2] [] [] t178695 = true := by
  decide +kernel
def t178694 : CertTree := (.conflictDup 1 3 5 7)
theorem t178694_ok : checkTreeNode 12 85 13 [1,9,7,6,8,12,4,11,0,3,2] [] [] t178694 = true := by
  decide +kernel
def t178693 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178693_ok : checkTreeNode 12 85 13 [1,9,7,6,8,0,4,11,0,3,2] [12] [] t178693 = true := by
  decide +kernel
def t178692 : CertTree := (.conflictDup 3 5 8 11)
theorem t178692_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,4,10,12,3,2] [] [] t178692 = true := by
  decide +kernel
def t178691 : CertTree := (.conflictDup 0 3 5 7)
theorem t178691_ok : checkTreeNode 12 85 13 [1,8,7,6,11,12,4,10,0,3,2] [] [] t178691 = true := by
  decide +kernel
def t178690 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178690_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,4,10,0,3,2] [12] [] t178690 = true := by
  decide +kernel
def t178689 : CertTree := (.branch false t198071 [(2,t198072),(5,t198073)])
theorem t178689_ok : checkTreeNode 12 85 13 [1,7,0,6,10,0,4,11,9,3,2] [] [] t178689 = true := by
  dsimp only [t178689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198071_ok,t198072_ok,t198073_ok]
  decide +kernel
def t178688 : CertTree := (.branch false t198068 [(2,t198069),(7,t198070)])
theorem t178688_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,4,0,9,3,2] [] [] t178688 = true := by
  dsimp only [t178688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198068_ok,t198069_ok,t198070_ok]
  decide +kernel
def t178687 : CertTree := (.branch false t198065 [(5,t198066),(7,t198067)])
theorem t178687_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,4,0,9,3,2] [] [] t178687 = true := by
  dsimp only [t178687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198065_ok,t198066_ok,t198067_ok]
  decide +kernel
def t178686 : CertTree := (.conflictDup 3 5 8 11)
theorem t178686_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,4,9,12,3,2] [] [] t178686 = true := by
  decide +kernel
def t178685 : CertTree := (.conflictDup 1 4 4 7)
theorem t178685_ok : checkTreeNode 12 85 13 [1,7,12,6,11,10,4,9,0,3,2] [] [] t178685 = true := by
  decide +kernel
def t178684 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178684_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,4,9,0,3,2] [12] [] t178684 = true := by
  decide +kernel
def t178683 : CertTree := (.conflictDup 2 4 8 11)
theorem t178683_ok : checkTreeNode 12 85 13 [1,7,11,6,0,10,4,9,12,3,2] [] [] t178683 = true := by
  decide +kernel
def t178682 : CertTree := (.conflictDup 1 3 3 5)
theorem t178682_ok : checkTreeNode 12 85 13 [1,7,11,6,12,10,4,9,0,3,2] [] [] t178682 = true := by
  decide +kernel
def t178681 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178681_ok : checkTreeNode 12 85 13 [1,7,11,6,0,10,4,9,0,3,2] [12] [] t178681 = true := by
  decide +kernel
def t178680 : CertTree := (.conflictDup 5 7 8 10)
theorem t178680_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,4,9,12,3,2] [] [] t178680 = true := by
  decide +kernel
def t178679 : CertTree := (.conflictDup 1 4 4 7)
theorem t178679_ok : checkTreeNode 12 85 13 [1,7,12,6,10,11,4,9,0,3,2] [] [] t178679 = true := by
  decide +kernel
def t178678 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178678_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,4,9,0,3,2] [12] [] t178678 = true := by
  decide +kernel
def t178677 : CertTree := (.conflictDup 2 4 8 11)
theorem t178677_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,4,9,12,3,2] [] [] t178677 = true := by
  decide +kernel
def t178676 : CertTree := (.conflictDup 0 4 5 8)
theorem t178676_ok : checkTreeNode 12 85 13 [1,7,11,6,10,12,4,9,0,3,2] [] [] t178676 = true := by
  decide +kernel
def t178675 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178675_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,4,9,0,3,2] [12] [] t178675 = true := by
  decide +kernel
def t178674 : CertTree := (.conflictDup 3 5 8 11)
theorem t178674_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,4,10,12,3,2] [] [] t178674 = true := by
  decide +kernel
def t178673 : CertTree := (.conflictDup 0 3 4 6)
theorem t178673_ok : checkTreeNode 12 85 13 [1,7,12,6,11,9,4,10,0,3,2] [] [] t178673 = true := by
  decide +kernel
def t178672 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178672_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,4,10,0,3,2] [12] [] t178672 = true := by
  decide +kernel
def t178671 : CertTree := (.conflictDup 2 4 8 11)
theorem t178671_ok : checkTreeNode 12 85 13 [1,7,11,6,0,9,4,10,12,3,2] [] [] t178671 = true := by
  decide +kernel
def t178670 : CertTree := (.conflictDup 0 4 4 7)
theorem t178670_ok : checkTreeNode 12 85 13 [1,7,11,6,12,9,4,10,0,3,2] [] [] t178670 = true := by
  decide +kernel
def t178669 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178669_ok : checkTreeNode 12 85 13 [1,7,11,6,0,9,4,10,0,3,2] [12] [] t178669 = true := by
  decide +kernel
def t178668 : CertTree := (.conflictDup 6 8 8 10)
theorem t178668_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,4,11,12,3,2] [] [] t178668 = true := by
  decide +kernel
def t178667 : CertTree := (.conflictDup 1 3 4 6)
theorem t178667_ok : checkTreeNode 12 85 13 [1,7,12,6,10,9,4,11,0,3,2] [] [] t178667 = true := by
  decide +kernel
def t178666 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178666_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,4,11,0,3,2] [12] [] t178666 = true := by
  decide +kernel
def t178665 : CertTree := (.conflictDup 2 4 8 11)
theorem t178665_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,4,10,12,3,2] [] [] t178665 = true := by
  decide +kernel
def t178664 : CertTree := (.conflictDup 2 5 5 8)
theorem t178664_ok : checkTreeNode 12 85 13 [1,7,11,6,9,12,4,10,0,3,2] [] [] t178664 = true := by
  decide +kernel
def t178663 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178663_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,4,10,0,3,2] [12] [] t178663 = true := by
  decide +kernel
def t146154 : CertTree := (.advance 6 8 t178738)
theorem t146154_ok : checkTreeNode 12 85 12 [1,9,0,6,0,7,4,8,0,3,2] [] [] t146154 = true := by
  dsimp only [t146154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178738_ok]
  decide +kernel
def t146153 : CertTree := (.branch false t178734 [(2,t178735),(7,t178736),(8,t178737)])
theorem t146153_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,4,0,0,3,2] [] [] t146153 = true := by
  dsimp only [t146153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178734_ok,t178735_ok,t178736_ok,t178737_ok]
  decide +kernel
def t146152 : CertTree := (.branch false t178730 [(4,t178731),(7,t178732),(8,t178733)])
theorem t146152_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,4,0,0,3,2] [] [] t146152 = true := by
  dsimp only [t146152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178730_ok,t178731_ok,t178732_ok,t178733_ok]
  decide +kernel
def t146151 : CertTree := (.branch false t178726 [(2,t178727),(4,t178728),(7,t178729)])
theorem t146151_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,4,0,10,3,2] [] [] t146151 = true := by
  dsimp only [t146151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178726_ok,t178727_ok,t178728_ok,t178729_ok]
  decide +kernel
def t146150 : CertTree := (.branch false t178722 [(2,t178723),(4,t178724),(8,t178725)])
theorem t146150_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,4,10,0,3,2] [] [] t146150 = true := by
  dsimp only [t146150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178722_ok,t178723_ok,t178724_ok,t178725_ok]
  decide +kernel
def t146149 : CertTree := (.branch false t178718 [(2,t178719),(7,t178720),(8,t178721)])
theorem t146149_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,4,0,0,3,2] [] [] t146149 = true := by
  dsimp only [t146149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178718_ok,t178719_ok,t178720_ok,t178721_ok]
  decide +kernel
def t146148 : CertTree := (.branch false t178714 [(4,t178715),(7,t178716),(8,t178717)])
theorem t146148_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,4,0,0,3,2] [] [] t146148 = true := by
  dsimp only [t146148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178714_ok,t178715_ok,t178716_ok,t178717_ok]
  decide +kernel
def t146147 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t146147_ok : checkTreeNode 12 85 12 [1,9,0,6,7,0,4,8,11,3,2] [] [] t146147 = true := by
  decide +kernel
def t146146 : CertTree := (.advance 6 8 t178713)
theorem t146146_ok : checkTreeNode 12 85 12 [1,9,0,6,7,11,4,8,0,3,2] [] [] t146146 = true := by
  dsimp only [t146146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178713_ok]
  decide +kernel
def t146145 : CertTree := (.advance 6 8 t178712)
theorem t146145_ok : checkTreeNode 12 85 12 [1,9,11,6,7,0,4,8,0,3,2] [] [] t146145 = true := by
  dsimp only [t146145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178712_ok]
  decide +kernel
def t146144 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146144_ok : checkTreeNode 12 85 12 [1,9,0,6,7,0,4,8,0,3,2] [11] [] t146144 = true := by
  decide +kernel
def t146143 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t146143_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,4,0,11,3,2] [] [] t146143 = true := by
  decide +kernel
def t146142 : CertTree := (.conflictDup 4 6 6 8)
theorem t146142_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,4,11,0,3,2] [] [] t146142 = true := by
  decide +kernel
def t146141 : CertTree := (.conflictDup 0 3 3 6)
theorem t146141_ok : checkTreeNode 12 85 12 [1,9,11,6,7,8,4,0,0,3,2] [] [] t146141 = true := by
  decide +kernel
def t146140 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146140_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,4,0,0,3,2] [11] [] t146140 = true := by
  decide +kernel
def t146139 : CertTree := (.conflictDup 2 4 8 10)
theorem t146139_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,4,0,11,3,2] [] [] t146139 = true := by
  decide +kernel
def t146138 : CertTree := (.branch false t178709 [(5,t178710),(8,t178711)])
theorem t146138_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,4,11,0,3,2] [] [] t146138 = true := by
  dsimp only [t146138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178709_ok,t178710_ok,t178711_ok]
  decide +kernel
def t146137 : CertTree := (.conflictDup 0 3 4 6)
theorem t146137_ok : checkTreeNode 12 85 12 [1,9,8,6,7,11,4,0,0,3,2] [] [] t146137 = true := by
  decide +kernel
def t146136 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146136_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,4,0,0,3,2] [11] [] t146136 = true := by
  decide +kernel
def t146135 : CertTree := (.conflictDup 6 8 8 10)
theorem t146135_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,4,10,11,3,2] [] [] t146135 = true := by
  decide +kernel
def t146134 : CertTree := (.branch false t178706 [(2,t178707),(8,t178708)])
theorem t146134_ok : checkTreeNode 12 85 12 [1,8,0,6,7,11,4,10,0,3,2] [] [] t146134 = true := by
  dsimp only [t146134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178706_ok,t178707_ok,t178708_ok]
  decide +kernel
def t146133 : CertTree := (.branch false t178703 [(5,t178704),(8,t178705)])
theorem t146133_ok : checkTreeNode 12 85 12 [1,8,11,6,7,0,4,10,0,3,2] [] [] t146133 = true := by
  dsimp only [t146133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178703_ok,t178704_ok,t178705_ok]
  decide +kernel
def t146132 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146132_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,4,10,0,3,2] [11] [] t146132 = true := by
  decide +kernel
def t146131 : CertTree := (.conflictDup 5 7 8 10)
theorem t146131_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,4,0,11,3,2] [] [] t146131 = true := by
  decide +kernel
def t146130 : CertTree := (.branch false t178700 [(2,t178701),(8,t178702)])
theorem t146130_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,4,11,0,3,2] [] [] t146130 = true := by
  dsimp only [t146130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178700_ok,t178701_ok,t178702_ok]
  decide +kernel
def t146129 : CertTree := (.conflictDup 2 4 4 6)
theorem t146129_ok : checkTreeNode 12 85 12 [1,8,11,6,7,10,4,0,0,3,2] [] [] t146129 = true := by
  decide +kernel
def t146128 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146128_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,4,0,0,3,2] [11] [] t146128 = true := by
  decide +kernel
def t146127 : CertTree := (.conflictDup 2 4 8 11)
theorem t146127_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,4,0,11,3,2] [] [] t146127 = true := by
  decide +kernel
def t146126 : CertTree := (.branch false t178697 [(5,t178698),(8,t178699)])
theorem t146126_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,4,11,0,3,2] [] [] t146126 = true := by
  dsimp only [t146126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178697_ok,t178698_ok,t178699_ok]
  decide +kernel
def t146125 : CertTree := (.conflictDup 1 3 4 6)
theorem t146125_ok : checkTreeNode 12 85 12 [1,8,10,6,7,11,4,0,0,3,2] [] [] t146125 = true := by
  decide +kernel
def t146124 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146124_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,4,0,0,3,2] [11] [] t146124 = true := by
  decide +kernel
def t146123 : CertTree := (.advance 6 8 t178696)
theorem t146123_ok : checkTreeNode 12 85 12 [1,10,7,6,9,0,4,8,0,3,2] [] [] t146123 = true := by
  dsimp only [t146123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178696_ok]
  decide +kernel
def t146122 : CertTree := (.conflictDup 1 3 8 11)
theorem t146122_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,4,8,11,3,2] [] [] t146122 = true := by
  decide +kernel
def t146121 : CertTree := (.conflictDup 0 4 5 8)
theorem t146121_ok : checkTreeNode 12 85 12 [1,9,7,6,0,11,4,8,0,3,2] [] [] t146121 = true := by
  decide +kernel
def t146120 : CertTree := (.conflictDup 0 3 3 5)
theorem t146120_ok : checkTreeNode 12 85 12 [1,9,7,6,11,0,4,8,0,3,2] [] [] t146120 = true := by
  decide +kernel
def t146119 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146119_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,4,8,0,3,2] [11] [] t146119 = true := by
  decide +kernel
def t146118 : CertTree := (.conflictDup 1 3 8 11)
theorem t146118_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,4,0,11,3,2] [] [] t146118 = true := by
  decide +kernel
def t146117 : CertTree := (.conflictDup 0 4 5 8)
theorem t146117_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,4,11,0,3,2] [] [] t146117 = true := by
  decide +kernel
def t146116 : CertTree := (.conflictDup 0 4 4 7)
theorem t146116_ok : checkTreeNode 12 85 12 [1,9,7,6,11,8,4,0,0,3,2] [] [] t146116 = true := by
  decide +kernel
def t146115 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t146115_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,4,0,0,3,2] [11] [] t146115 = true := by
  decide +kernel
def t146114 : CertTree := (.conflictDup 1 3 8 11)
theorem t146114_ok : checkTreeNode 12 85 12 [1,9,7,6,8,0,4,0,11,3,2] [] [] t146114 = true := by
  decide +kernel
def t146113 : CertTree := (.branch false t178693 [(5,t178694),(8,t178695)])
theorem t146113_ok : checkTreeNode 12 85 12 [1,9,7,6,8,0,4,11,0,3,2] [] [] t146113 = true := by
  dsimp only [t146113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178693_ok,t178694_ok,t178695_ok]
  decide +kernel
def t146112 : CertTree := (.conflictDup 0 4 4 7)
theorem t146112_ok : checkTreeNode 12 85 12 [1,9,7,6,8,11,4,0,0,3,2] [] [] t146112 = true := by
  decide +kernel
def t146111 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146111_ok : checkTreeNode 12 85 12 [1,9,7,6,8,0,4,0,0,3,2] [11] [] t146111 = true := by
  decide +kernel
def t146110 : CertTree := (.conflictDup 0 3 8 11)
theorem t146110_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,4,10,11,3,2] [] [] t146110 = true := by
  decide +kernel
def t146109 : CertTree := (.conflictDup 1 3 5 7)
theorem t146109_ok : checkTreeNode 12 85 12 [1,8,7,6,0,11,4,10,0,3,2] [] [] t146109 = true := by
  decide +kernel
def t146108 : CertTree := (.branch false t178690 [(5,t178691),(8,t178692)])
theorem t146108_ok : checkTreeNode 12 85 12 [1,8,7,6,11,0,4,10,0,3,2] [] [] t146108 = true := by
  dsimp only [t146108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178690_ok,t178691_ok,t178692_ok]
  decide +kernel
def t146107 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146107_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,4,10,0,3,2] [11] [] t146107 = true := by
  decide +kernel
def t146106 : CertTree := (.conflictDup 0 3 8 11)
theorem t146106_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,4,0,11,3,2] [] [] t146106 = true := by
  decide +kernel
def t146105 : CertTree := (.conflictDup 1 3 6 8)
theorem t146105_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,4,11,0,3,2] [] [] t146105 = true := by
  decide +kernel
def t146104 : CertTree := (.conflictDup 1 4 4 6)
theorem t146104_ok : checkTreeNode 12 85 12 [1,8,7,6,11,10,4,0,0,3,2] [] [] t146104 = true := by
  decide +kernel
def t146103 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t146103_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,4,0,0,3,2] [11] [] t146103 = true := by
  decide +kernel
def t146102 : CertTree := (.advance 8 10 t178689)
theorem t146102_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,4,11,9,3,2] [] [] t146102 = true := by
  dsimp only [t146102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178689_ok]
  decide +kernel
def t146101 : CertTree := (.advance 8 10 t178688)
theorem t146101_ok : checkTreeNode 12 85 12 [1,7,0,6,10,11,4,0,9,3,2] [] [] t146101 = true := by
  dsimp only [t146101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178688_ok]
  decide +kernel
def t146100 : CertTree := (.advance 8 10 t178687)
theorem t146100_ok : checkTreeNode 12 85 12 [1,7,11,6,10,0,4,0,9,3,2] [] [] t146100 = true := by
  dsimp only [t146100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178687_ok]
  decide +kernel
def t146099 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t146099_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,4,0,9,3,2] [11] [] t146099 = true := by
  decide +kernel
def t146098 : CertTree := (.conflictDup 5 7 8 10)
theorem t146098_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,4,9,11,3,2] [] [] t146098 = true := by
  decide +kernel
def t146097 : CertTree := (.branch false t178684 [(2,t178685),(8,t178686)])
theorem t146097_ok : checkTreeNode 12 85 12 [1,7,0,6,11,10,4,9,0,3,2] [] [] t146097 = true := by
  dsimp only [t146097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178684_ok,t178685_ok,t178686_ok]
  decide +kernel
def t146096 : CertTree := (.branch false t178681 [(4,t178682),(8,t178683)])
theorem t146096_ok : checkTreeNode 12 85 12 [1,7,11,6,0,10,4,9,0,3,2] [] [] t146096 = true := by
  dsimp only [t146096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178681_ok,t178682_ok,t178683_ok]
  decide +kernel
def t146095 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146095_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,4,9,0,3,2] [11] [] t146095 = true := by
  decide +kernel
def t146094 : CertTree := (.conflictDup 3 5 8 11)
theorem t146094_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,4,9,11,3,2] [] [] t146094 = true := by
  decide +kernel
def t146093 : CertTree := (.branch false t178678 [(2,t178679),(8,t178680)])
theorem t146093_ok : checkTreeNode 12 85 12 [1,7,0,6,10,11,4,9,0,3,2] [] [] t146093 = true := by
  dsimp only [t146093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178678_ok,t178679_ok,t178680_ok]
  decide +kernel
def t146092 : CertTree := (.branch false t178675 [(5,t178676),(8,t178677)])
theorem t146092_ok : checkTreeNode 12 85 12 [1,7,11,6,10,0,4,9,0,3,2] [] [] t146092 = true := by
  dsimp only [t146092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178675_ok,t178676_ok,t178677_ok]
  decide +kernel
def t146091 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146091_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,4,9,0,3,2] [11] [] t146091 = true := by
  decide +kernel
def t146090 : CertTree := (.conflictDup 2 4 8 11)
theorem t146090_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,4,9,11,3,2] [] [] t146090 = true := by
  decide +kernel
def t146089 : CertTree := (.conflictDup 0 4 5 8)
theorem t146089_ok : checkTreeNode 12 85 12 [1,7,10,6,0,11,4,9,0,3,2] [] [] t146089 = true := by
  decide +kernel
def t146088 : CertTree := (.conflictDup 1 3 3 5)
theorem t146088_ok : checkTreeNode 12 85 12 [1,7,10,6,11,0,4,9,0,3,2] [] [] t146088 = true := by
  decide +kernel
def t146087 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146087_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,4,9,0,3,2] [11] [] t146087 = true := by
  decide +kernel
def t146086 : CertTree := (.conflictDup 6 8 8 10)
theorem t146086_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,4,10,11,3,2] [] [] t146086 = true := by
  decide +kernel
def t146085 : CertTree := (.branch false t178672 [(2,t178673),(8,t178674)])
theorem t146085_ok : checkTreeNode 12 85 12 [1,7,0,6,11,9,4,10,0,3,2] [] [] t146085 = true := by
  dsimp only [t146085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178672_ok,t178673_ok,t178674_ok]
  decide +kernel
def t146084 : CertTree := (.branch false t178669 [(4,t178670),(8,t178671)])
theorem t146084_ok : checkTreeNode 12 85 12 [1,7,11,6,0,9,4,10,0,3,2] [] [] t146084 = true := by
  dsimp only [t146084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178669_ok,t178670_ok,t178671_ok]
  decide +kernel
def t146083 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146083_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,4,10,0,3,2] [11] [] t146083 = true := by
  decide +kernel
def t146082 : CertTree := (.conflictDup 3 5 8 11)
theorem t146082_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,4,0,11,3,2] [] [] t146082 = true := by
  decide +kernel
def t146081 : CertTree := (.branch false t178666 [(2,t178667),(8,t178668)])
theorem t146081_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,4,11,0,3,2] [] [] t146081 = true := by
  dsimp only [t146081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178666_ok,t178667_ok,t178668_ok]
  decide +kernel
def t146080 : CertTree := (.conflictDup 0 3 4 6)
theorem t146080_ok : checkTreeNode 12 85 12 [1,7,11,6,10,9,4,0,0,3,2] [] [] t146080 = true := by
  decide +kernel
def t146079 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146079_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,4,0,0,3,2] [11] [] t146079 = true := by
  decide +kernel
def t146078 : CertTree := (.conflictDup 2 4 8 11)
theorem t146078_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,4,0,11,3,2] [] [] t146078 = true := by
  decide +kernel
def t146077 : CertTree := (.conflictDup 0 4 5 8)
theorem t146077_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,4,11,0,3,2] [] [] t146077 = true := by
  decide +kernel
def t146076 : CertTree := (.conflictDup 0 4 4 7)
theorem t146076_ok : checkTreeNode 12 85 12 [1,7,10,6,11,9,4,0,0,3,2] [] [] t146076 = true := by
  decide +kernel
def t146075 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t146075_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,4,0,0,3,2] [11] [] t146075 = true := by
  decide +kernel
def t146074 : CertTree := (.conflictDup 6 8 8 10)
theorem t146074_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,4,10,11,3,2] [] [] t146074 = true := by
  decide +kernel
def t146073 : CertTree := (.conflictDup 3 5 5 7)
theorem t146073_ok : checkTreeNode 12 85 12 [1,7,0,6,9,11,4,10,0,3,2] [] [] t146073 = true := by
  decide +kernel
def t146072 : CertTree := (.branch false t178663 [(5,t178664),(8,t178665)])
theorem t146072_ok : checkTreeNode 12 85 12 [1,7,11,6,9,0,4,10,0,3,2] [] [] t146072 = true := by
  dsimp only [t146072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178663_ok,t178664_ok,t178665_ok]
  decide +kernel
def t146071 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146071_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,4,10,0,3,2] [11] [] t146071 = true := by
  decide +kernel
def t146070 : CertTree := (.conflictDup 5 7 8 10)
theorem t146070_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,4,0,11,3,2] [] [] t146070 = true := by
  decide +kernel
def t146069 : CertTree := (.conflictDup 3 5 6 8)
theorem t146069_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,4,11,0,3,2] [] [] t146069 = true := by
  decide +kernel
def t146068 : CertTree := (.conflictDup 0 3 4 6)
theorem t146068_ok : checkTreeNode 12 85 12 [1,7,11,6,9,10,4,0,0,3,2] [] [] t146068 = true := by
  decide +kernel
def t146067 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t146067_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,4,0,0,3,2] [11] [] t146067 = true := by
  decide +kernel
def t146066 : CertTree := (.conflictDup 2 4 8 11)
theorem t146066_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,4,0,11,3,2] [] [] t146066 = true := by
  decide +kernel
def t146065 : CertTree := (.conflictDup 3 5 6 8)
theorem t146065_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,4,11,0,3,2] [] [] t146065 = true := by
  decide +kernel
def t146064 : CertTree := (.conflictDup 3 5 5 7)
theorem t146064_ok : checkTreeNode 12 85 12 [1,7,10,6,9,11,4,0,0,3,2] [] [] t146064 = true := by
  decide +kernel
def t146063 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146063_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,4,0,0,3,2] [11] [] t146063 = true := by
  decide +kernel
def t146062 : CertTree := (.conflictDup 1 3 8 11)
theorem t146062_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,4,10,11,3,2] [] [] t146062 = true := by
  decide +kernel
def t146061 : CertTree := (.conflictDup 2 4 5 7)
theorem t146061_ok : checkTreeNode 12 85 12 [1,7,9,6,0,11,4,10,0,3,2] [] [] t146061 = true := by
  decide +kernel
def t146060 : CertTree := (.conflictDup 0 3 3 5)
theorem t146060_ok : checkTreeNode 12 85 12 [1,7,9,6,11,0,4,10,0,3,2] [] [] t146060 = true := by
  decide +kernel
def t146059 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146059_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,4,10,0,3,2] [11] [] t146059 = true := by
  decide +kernel
def t146058 : CertTree := (.conflictDup 1 3 8 11)
theorem t146058_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,4,0,11,3,2] [] [] t146058 = true := by
  decide +kernel
def t146057 : CertTree := (.conflictDup 2 4 6 8)
theorem t146057_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,4,11,0,3,2] [] [] t146057 = true := by
  decide +kernel
def t146056 : CertTree := (.conflictDup 0 3 3 5)
theorem t146056_ok : checkTreeNode 12 85 12 [1,7,9,6,11,10,4,0,0,3,2] [] [] t146056 = true := by
  decide +kernel
def t146055 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t146055_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,4,0,0,3,2] [11] [] t146055 = true := by
  decide +kernel
def t106525 : CertTree := (.conflictDup 2 4 8 11)
theorem t106525_ok : checkTreeNode 12 85 11 [1,0,9,6,0,7,4,8,10,3,2] [] [] t106525 = true := by
  decide +kernel
def t106524 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t106524_ok : checkTreeNode 12 85 11 [1,0,9,6,10,7,4,8,0,3,2] [] [] t106524 = true := by
  decide +kernel
def t106523 : CertTree := (.conflictDup 1 3 5 8)
theorem t106523_ok : checkTreeNode 12 85 11 [1,10,9,6,0,7,4,8,0,3,2] [] [] t106523 = true := by
  decide +kernel
def t106522 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106522_ok : checkTreeNode 12 85 11 [1,0,9,6,0,7,4,8,0,3,2] [10] [] t106522 = true := by
  decide +kernel
def t106521 : CertTree := (.advance 5 7 t146154)
theorem t106521_ok : checkTreeNode 12 85 11 [1,9,0,6,0,7,4,8,0,3,2] [] [] t106521 = true := by
  dsimp only [t106521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146154_ok]
  decide +kernel
def t106520 : CertTree := (.advance 5 7 t146153)
theorem t106520_ok : checkTreeNode 12 85 11 [1,9,0,6,8,7,4,0,0,3,2] [] [] t106520 = true := by
  dsimp only [t106520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146153_ok]
  decide +kernel
def t106519 : CertTree := (.conflictDup 6 8 8 10)
theorem t106519_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,4,9,10,3,2] [] [] t106519 = true := by
  decide +kernel
def t106518 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t106518_ok : checkTreeNode 12 85 11 [1,0,8,6,10,7,4,9,0,3,2] [] [] t106518 = true := by
  decide +kernel
def t106517 : CertTree := (.conflictDup 0 2 5 7)
theorem t106517_ok : checkTreeNode 12 85 11 [1,10,8,6,0,7,4,9,0,3,2] [] [] t106517 = true := by
  decide +kernel
def t106516 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106516_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,4,9,0,3,2] [10] [] t106516 = true := by
  decide +kernel
def t106515 : CertTree := (.conflictDup 3 5 8 11)
theorem t106515_ok : checkTreeNode 12 85 11 [1,0,8,6,9,7,4,0,10,3,2] [] [] t106515 = true := by
  decide +kernel
def t106514 : CertTree := (.conflictDup 2 4 6 8)
theorem t106514_ok : checkTreeNode 12 85 11 [1,0,8,6,9,7,4,10,0,3,2] [] [] t106514 = true := by
  decide +kernel
def t106513 : CertTree := (.conflictDup 0 2 5 7)
theorem t106513_ok : checkTreeNode 12 85 11 [1,10,8,6,9,7,4,0,0,3,2] [] [] t106513 = true := by
  decide +kernel
def t106512 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t106512_ok : checkTreeNode 12 85 11 [1,0,8,6,9,7,4,0,0,3,2] [10] [] t106512 = true := by
  decide +kernel
def t106511 : CertTree := (.advance 5 7 t146152)
theorem t106511_ok : checkTreeNode 12 85 11 [1,9,8,6,0,7,4,0,0,3,2] [] [] t106511 = true := by
  dsimp only [t106511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146152_ok]
  decide +kernel
def t106510 : CertTree := (.advance 5 7 t146151)
theorem t106510_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,4,0,10,3,2] [] [] t106510 = true := by
  dsimp only [t106510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146151_ok]
  decide +kernel
def t106509 : CertTree := (.advance 5 7 t146150)
theorem t106509_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,4,10,0,3,2] [] [] t106509 = true := by
  dsimp only [t106509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146150_ok]
  decide +kernel
def t106508 : CertTree := (.advance 5 7 t146149)
theorem t106508_ok : checkTreeNode 12 85 11 [1,8,0,6,10,7,4,0,0,3,2] [] [] t106508 = true := by
  dsimp only [t106508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146149_ok]
  decide +kernel
def t106507 : CertTree := (.advance 5 7 t146148)
theorem t106507_ok : checkTreeNode 12 85 11 [1,8,10,6,0,7,4,0,0,3,2] [] [] t106507 = true := by
  dsimp only [t106507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146148_ok]
  decide +kernel
def t106506 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t106506_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,4,0,0,3,2] [10] [] t106506 = true := by
  decide +kernel
def t106505 : CertTree := (.branch false t146144 [(2,t146145),(5,t146146),(8,t146147)])
theorem t106505_ok : checkTreeNode 12 85 11 [1,9,0,6,7,0,4,8,0,3,2] [] [] t106505 = true := by
  dsimp only [t106505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146144_ok,t146145_ok,t146146_ok,t146147_ok]
  decide +kernel
def t106504 : CertTree := (.branch false t146140 [(2,t146141),(7,t146142),(8,t146143)])
theorem t106504_ok : checkTreeNode 12 85 11 [1,9,0,6,7,8,4,0,0,3,2] [] [] t106504 = true := by
  dsimp only [t106504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146140_ok,t146141_ok,t146142_ok,t146143_ok]
  decide +kernel
def t106503 : CertTree := (.branch false t146136 [(5,t146137),(7,t146138),(8,t146139)])
theorem t106503_ok : checkTreeNode 12 85 11 [1,9,8,6,7,0,4,0,0,3,2] [] [] t106503 = true := by
  dsimp only [t106503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146136_ok,t146137_ok,t146138_ok,t146139_ok]
  decide +kernel
def t106502 : CertTree := (.conflictDup 3 5 8 10)
theorem t106502_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,4,0,10,3,2] [] [] t106502 = true := by
  decide +kernel
def t106501 : CertTree := (.branch false t146132 [(2,t146133),(5,t146134),(8,t146135)])
theorem t106501_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,4,10,0,3,2] [] [] t106501 = true := by
  dsimp only [t106501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146132_ok,t146133_ok,t146134_ok,t146135_ok]
  decide +kernel
def t106500 : CertTree := (.branch false t146128 [(2,t146129),(7,t146130),(8,t146131)])
theorem t106500_ok : checkTreeNode 12 85 11 [1,8,0,6,7,10,4,0,0,3,2] [] [] t106500 = true := by
  dsimp only [t106500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146128_ok,t146129_ok,t146130_ok,t146131_ok]
  decide +kernel
def t106499 : CertTree := (.branch false t146124 [(5,t146125),(7,t146126),(8,t146127)])
theorem t106499_ok : checkTreeNode 12 85 11 [1,8,10,6,7,0,4,0,0,3,2] [] [] t106499 = true := by
  dsimp only [t106499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146124_ok,t146125_ok,t146126_ok,t146127_ok]
  decide +kernel
def t106498 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t106498_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,4,0,0,3,2] [10] [] t106498 = true := by
  decide +kernel
def t106497 : CertTree := (.conflictDup 3 5 8 11)
theorem t106497_ok : checkTreeNode 12 85 11 [1,0,7,6,9,0,4,8,10,3,2] [] [] t106497 = true := by
  decide +kernel
def t106496 : CertTree := (.conflictDup 2 5 5 8)
theorem t106496_ok : checkTreeNode 12 85 11 [1,0,7,6,9,10,4,8,0,3,2] [] [] t106496 = true := by
  decide +kernel
def t106495 : CertTree := (.advance 0 2 t146123)
theorem t106495_ok : checkTreeNode 12 85 11 [1,10,7,6,9,0,4,8,0,3,2] [] [] t106495 = true := by
  dsimp only [t106495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146123_ok]
  decide +kernel
def t106494 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106494_ok : checkTreeNode 12 85 11 [1,0,7,6,9,0,4,8,0,3,2] [10] [] t106494 = true := by
  decide +kernel
def t106493 : CertTree := (.branch false t146119 [(4,t146120),(5,t146121),(8,t146122)])
theorem t106493_ok : checkTreeNode 12 85 11 [1,9,7,6,0,0,4,8,0,3,2] [] [] t106493 = true := by
  dsimp only [t106493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146119_ok,t146120_ok,t146121_ok,t146122_ok]
  decide +kernel
def t106492 : CertTree := (.branch false t146115 [(4,t146116),(7,t146117),(8,t146118)])
theorem t106492_ok : checkTreeNode 12 85 11 [1,9,7,6,0,8,4,0,0,3,2] [] [] t106492 = true := by
  dsimp only [t106492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146115_ok,t146116_ok,t146117_ok,t146118_ok]
  decide +kernel
def t106491 : CertTree := (.branch false t146111 [(5,t146112),(7,t146113),(8,t146114)])
theorem t106491_ok : checkTreeNode 12 85 11 [1,9,7,6,8,0,4,0,0,3,2] [] [] t106491 = true := by
  dsimp only [t106491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146111_ok,t146112_ok,t146113_ok,t146114_ok]
  decide +kernel
def t106490 : CertTree := (.conflictDup 1 3 8 11)
theorem t106490_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,4,0,10,3,2] [] [] t106490 = true := by
  decide +kernel
def t106489 : CertTree := (.branch false t146107 [(4,t146108),(5,t146109),(8,t146110)])
theorem t106489_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,4,10,0,3,2] [] [] t106489 = true := by
  dsimp only [t106489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146107_ok,t146108_ok,t146109_ok,t146110_ok]
  decide +kernel
def t106488 : CertTree := (.branch false t146103 [(4,t146104),(7,t146105),(8,t146106)])
theorem t106488_ok : checkTreeNode 12 85 11 [1,8,7,6,0,10,4,0,0,3,2] [] [] t106488 = true := by
  dsimp only [t106488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146103_ok,t146104_ok,t146105_ok,t146106_ok]
  decide +kernel
def t106487 : CertTree := (.conflictDup 0 3 3 5)
theorem t106487_ok : checkTreeNode 12 85 11 [1,8,7,6,10,0,4,0,0,3,2] [] [] t106487 = true := by
  decide +kernel
def t106486 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t106486_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,4,0,0,3,2] [10] [] t106486 = true := by
  decide +kernel
def t106485 : CertTree := (.conflictDup 6 8 8 11)
theorem t106485_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,10,9,3,2] [] [] t106485 = true := by
  decide +kernel
def t106484 : CertTree := (.conflictDup 5 7 8 11)
theorem t106484_ok : checkTreeNode 12 85 11 [1,7,0,6,0,10,4,0,9,3,2] [] [] t106484 = true := by
  decide +kernel
def t106483 : CertTree := (.branch false t146099 [(2,t146100),(5,t146101),(7,t146102)])
theorem t106483_ok : checkTreeNode 12 85 11 [1,7,0,6,10,0,4,0,9,3,2] [] [] t106483 = true := by
  dsimp only [t106483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146099_ok,t146100_ok,t146101_ok,t146102_ok]
  decide +kernel
def t106482 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t106482_ok : checkTreeNode 12 85 11 [1,7,10,6,0,0,4,0,9,3,2] [] [] t106482 = true := by
  decide +kernel
def t106481 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t106481_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,0,9,3,2] [10] [] t106481 = true := by
  decide +kernel
def t106480 : CertTree := (.conflictDup 6 8 8 10)
theorem t106480_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,9,10,3,2] [] [] t106480 = true := by
  decide +kernel
def t106479 : CertTree := (.branch false t146095 [(2,t146096),(4,t146097),(8,t146098)])
theorem t106479_ok : checkTreeNode 12 85 11 [1,7,0,6,0,10,4,9,0,3,2] [] [] t106479 = true := by
  dsimp only [t106479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146095_ok,t146096_ok,t146097_ok,t146098_ok]
  decide +kernel
def t106478 : CertTree := (.branch false t146091 [(2,t146092),(5,t146093),(8,t146094)])
theorem t106478_ok : checkTreeNode 12 85 11 [1,7,0,6,10,0,4,9,0,3,2] [] [] t106478 = true := by
  dsimp only [t106478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146091_ok,t146092_ok,t146093_ok,t146094_ok]
  decide +kernel
def t106477 : CertTree := (.branch false t146087 [(4,t146088),(5,t146089),(8,t146090)])
theorem t106477_ok : checkTreeNode 12 85 11 [1,7,10,6,0,0,4,9,0,3,2] [] [] t106477 = true := by
  dsimp only [t106477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146087_ok,t146088_ok,t146089_ok,t146090_ok]
  decide +kernel
def t106476 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106476_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,9,0,3,2] [10] [] t106476 = true := by
  decide +kernel
def t106475 : CertTree := (.conflictDup 5 7 8 10)
theorem t106475_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,4,0,10,3,2] [] [] t106475 = true := by
  decide +kernel
def t106474 : CertTree := (.branch false t146083 [(2,t146084),(4,t146085),(8,t146086)])
theorem t106474_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,4,10,0,3,2] [] [] t106474 = true := by
  dsimp only [t106474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146083_ok,t146084_ok,t146085_ok,t146086_ok]
  decide +kernel
def t106473 : CertTree := (.branch false t146079 [(2,t146080),(7,t146081),(8,t146082)])
theorem t106473_ok : checkTreeNode 12 85 11 [1,7,0,6,10,9,4,0,0,3,2] [] [] t106473 = true := by
  dsimp only [t106473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146079_ok,t146080_ok,t146081_ok,t146082_ok]
  decide +kernel
def t106472 : CertTree := (.branch false t146075 [(4,t146076),(7,t146077),(8,t146078)])
theorem t106472_ok : checkTreeNode 12 85 11 [1,7,10,6,0,9,4,0,0,3,2] [] [] t106472 = true := by
  dsimp only [t106472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146075_ok,t146076_ok,t146077_ok,t146078_ok]
  decide +kernel
def t106471 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t106471_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,4,0,0,3,2] [10] [] t106471 = true := by
  decide +kernel
def t106470 : CertTree := (.conflictDup 3 5 8 11)
theorem t106470_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,4,0,10,3,2] [] [] t106470 = true := by
  decide +kernel
def t106469 : CertTree := (.branch false t146071 [(2,t146072),(5,t146073),(8,t146074)])
theorem t106469_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,4,10,0,3,2] [] [] t106469 = true := by
  dsimp only [t106469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146071_ok,t146072_ok,t146073_ok,t146074_ok]
  decide +kernel
def t106468 : CertTree := (.branch false t146067 [(2,t146068),(7,t146069),(8,t146070)])
theorem t106468_ok : checkTreeNode 12 85 11 [1,7,0,6,9,10,4,0,0,3,2] [] [] t106468 = true := by
  dsimp only [t106468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146067_ok,t146068_ok,t146069_ok,t146070_ok]
  decide +kernel
def t106467 : CertTree := (.branch false t146063 [(5,t146064),(7,t146065),(8,t146066)])
theorem t106467_ok : checkTreeNode 12 85 11 [1,7,10,6,9,0,4,0,0,3,2] [] [] t106467 = true := by
  dsimp only [t106467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146063_ok,t146064_ok,t146065_ok,t146066_ok]
  decide +kernel
def t106466 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t106466_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,4,0,0,3,2] [10] [] t106466 = true := by
  decide +kernel
def t106465 : CertTree := (.conflictDup 2 4 8 11)
theorem t106465_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,4,0,10,3,2] [] [] t106465 = true := by
  decide +kernel
def t106464 : CertTree := (.branch false t146059 [(4,t146060),(5,t146061),(8,t146062)])
theorem t106464_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,4,10,0,3,2] [] [] t106464 = true := by
  dsimp only [t106464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146059_ok,t146060_ok,t146061_ok,t146062_ok]
  decide +kernel
def t106463 : CertTree := (.branch false t146055 [(4,t146056),(7,t146057),(8,t146058)])
theorem t106463_ok : checkTreeNode 12 85 11 [1,7,9,6,0,10,4,0,0,3,2] [] [] t106463 = true := by
  dsimp only [t106463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146055_ok,t146056_ok,t146057_ok,t146058_ok]
  decide +kernel
def t106462 : CertTree := (.conflictDup 1 3 3 5)
theorem t106462_ok : checkTreeNode 12 85 11 [1,7,9,6,10,0,4,0,0,3,2] [] [] t106462 = true := by
  decide +kernel
def t106461 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t106461_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,4,0,0,3,2] [10] [] t106461 = true := by
  decide +kernel
def t68498 : CertTree := (.conflictDup 6 8 8 10)
theorem t68498_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,4,8,9,3,2] [] [] t68498 = true := by
  decide +kernel
def t68497 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68497_ok : checkTreeNode 12 85 10 [1,0,0,6,9,7,4,8,0,3,2] [] [] t68497 = true := by
  decide +kernel
def t68496 : CertTree := (.branch false t106522 [(1,t106523),(4,t106524),(8,t106525)])
theorem t68496_ok : checkTreeNode 12 85 10 [1,0,9,6,0,7,4,8,0,3,2] [] [] t68496 = true := by
  dsimp only [t68496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106522_ok,t106523_ok,t106524_ok,t106525_ok]
  decide +kernel
def t68495 : CertTree := (.advance 0 2 t106521)
theorem t68495_ok : checkTreeNode 12 85 10 [1,9,0,6,0,7,4,8,0,3,2] [] [] t68495 = true := by
  dsimp only [t68495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106521_ok]
  decide +kernel
def t68494 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68494_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,4,8,0,3,2] [9] [] t68494 = true := by
  decide +kernel
def t68493 : CertTree := (.conflictDup 3 5 8 11)
theorem t68493_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,4,0,9,3,2] [] [] t68493 = true := by
  decide +kernel
def t68492 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68492_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,4,9,0,3,2] [] [] t68492 = true := by
  decide +kernel
def t68491 : CertTree := (.conflictDup 2 4 4 6)
theorem t68491_ok : checkTreeNode 12 85 10 [1,0,9,6,8,7,4,0,0,3,2] [] [] t68491 = true := by
  decide +kernel
def t68490 : CertTree := (.advance 0 2 t106520)
theorem t68490_ok : checkTreeNode 12 85 10 [1,9,0,6,8,7,4,0,0,3,2] [] [] t68490 = true := by
  dsimp only [t68490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106520_ok]
  decide +kernel
def t68489 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68489_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,4,0,0,3,2] [9] [] t68489 = true := by
  decide +kernel
def t68488 : CertTree := (.conflictDup 2 4 8 11)
theorem t68488_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,4,0,9,3,2] [] [] t68488 = true := by
  decide +kernel
def t68487 : CertTree := (.branch false t106516 [(1,t106517),(4,t106518),(8,t106519)])
theorem t68487_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,4,9,0,3,2] [] [] t68487 = true := by
  dsimp only [t68487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106516_ok,t106517_ok,t106518_ok,t106519_ok]
  decide +kernel
def t68486 : CertTree := (.branch false t106512 [(1,t106513),(7,t106514),(8,t106515)])
theorem t68486_ok : checkTreeNode 12 85 10 [1,0,8,6,9,7,4,0,0,3,2] [] [] t68486 = true := by
  dsimp only [t68486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106512_ok,t106513_ok,t106514_ok,t106515_ok]
  decide +kernel
def t68485 : CertTree := (.advance 0 2 t106511)
theorem t68485_ok : checkTreeNode 12 85 10 [1,9,8,6,0,7,4,0,0,3,2] [] [] t68485 = true := by
  dsimp only [t68485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106511_ok]
  decide +kernel
def t68484 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68484_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,4,0,0,3,2] [9] [] t68484 = true := by
  decide +kernel
def t68483 : CertTree := (.branch false t106506 [(2,t106507),(4,t106508),(7,t106509),(8,t106510)])
theorem t68483_ok : checkTreeNode 12 85 10 [1,8,0,6,0,7,4,0,0,3,2] [] [] t68483 = true := by
  dsimp only [t68483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106506_ok,t106507_ok,t106508_ok,t106509_ok,t106510_ok]
  decide +kernel
def t68482 : CertTree := (.conflictDup 6 8 8 10)
theorem t68482_ok : checkTreeNode 12 85 10 [1,0,0,6,7,0,4,8,9,3,2] [] [] t68482 = true := by
  decide +kernel
def t68481 : CertTree := (.conflictDup 3 5 5 7)
theorem t68481_ok : checkTreeNode 12 85 10 [1,0,0,6,7,9,4,8,0,3,2] [] [] t68481 = true := by
  decide +kernel
def t68480 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t68480_ok : checkTreeNode 12 85 10 [1,0,9,6,7,0,4,8,0,3,2] [] [] t68480 = true := by
  decide +kernel
def t68479 : CertTree := (.advance 0 2 t106505)
theorem t68479_ok : checkTreeNode 12 85 10 [1,9,0,6,7,0,4,8,0,3,2] [] [] t68479 = true := by
  dsimp only [t68479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106505_ok]
  decide +kernel
def t68478 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68478_ok : checkTreeNode 12 85 10 [1,0,0,6,7,0,4,8,0,3,2] [9] [] t68478 = true := by
  decide +kernel
def t68477 : CertTree := (.conflictDup 5 7 8 10)
theorem t68477_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,4,0,9,3,2] [] [] t68477 = true := by
  decide +kernel
def t68476 : CertTree := (.conflictDup 3 5 6 8)
theorem t68476_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,4,9,0,3,2] [] [] t68476 = true := by
  decide +kernel
def t68475 : CertTree := (.conflictDup 2 4 4 6)
theorem t68475_ok : checkTreeNode 12 85 10 [1,0,9,6,7,8,4,0,0,3,2] [] [] t68475 = true := by
  decide +kernel
def t68474 : CertTree := (.advance 0 2 t106504)
theorem t68474_ok : checkTreeNode 12 85 10 [1,9,0,6,7,8,4,0,0,3,2] [] [] t68474 = true := by
  dsimp only [t68474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106504_ok]
  decide +kernel
def t68473 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t68473_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,4,0,0,3,2] [9] [] t68473 = true := by
  decide +kernel
def t68472 : CertTree := (.conflictDup 2 4 8 11)
theorem t68472_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,4,0,9,3,2] [] [] t68472 = true := by
  decide +kernel
def t68471 : CertTree := (.conflictDup 3 5 6 8)
theorem t68471_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,4,9,0,3,2] [] [] t68471 = true := by
  decide +kernel
def t68470 : CertTree := (.conflictDup 3 5 5 7)
theorem t68470_ok : checkTreeNode 12 85 10 [1,0,8,6,7,9,4,0,0,3,2] [] [] t68470 = true := by
  decide +kernel
def t68469 : CertTree := (.advance 0 2 t106503)
theorem t68469_ok : checkTreeNode 12 85 10 [1,9,8,6,7,0,4,0,0,3,2] [] [] t68469 = true := by
  dsimp only [t68469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106503_ok]
  decide +kernel
def t68468 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t68468_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,4,0,0,3,2] [9] [] t68468 = true := by
  decide +kernel
def t68467 : CertTree := (.branch false t106498 [(2,t106499),(5,t106500),(7,t106501),(8,t106502)])
theorem t68467_ok : checkTreeNode 12 85 10 [1,8,0,6,7,0,4,0,0,3,2] [] [] t68467 = true := by
  dsimp only [t68467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106498_ok,t106499_ok,t106500_ok,t106501_ok,t106502_ok]
  decide +kernel
def t68466 : CertTree := (.conflictDup 6 8 8 10)
theorem t68466_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,4,8,9,3,2] [] [] t68466 = true := by
  decide +kernel
def t68465 : CertTree := (.conflictDup 2 4 5 7)
theorem t68465_ok : checkTreeNode 12 85 10 [1,0,7,6,0,9,4,8,0,3,2] [] [] t68465 = true := by
  decide +kernel
def t68464 : CertTree := (.branch false t106494 [(1,t106495),(5,t106496),(8,t106497)])
theorem t68464_ok : checkTreeNode 12 85 10 [1,0,7,6,9,0,4,8,0,3,2] [] [] t68464 = true := by
  dsimp only [t68464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106494_ok,t106495_ok,t106496_ok,t106497_ok]
  decide +kernel
def t68463 : CertTree := (.advance 0 2 t106493)
theorem t68463_ok : checkTreeNode 12 85 10 [1,9,7,6,0,0,4,8,0,3,2] [] [] t68463 = true := by
  dsimp only [t68463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106493_ok]
  decide +kernel
def t68462 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68462_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,4,8,0,3,2] [9] [] t68462 = true := by
  decide +kernel
def t68461 : CertTree := (.conflictDup 5 7 8 10)
theorem t68461_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,4,0,9,3,2] [] [] t68461 = true := by
  decide +kernel
def t68460 : CertTree := (.conflictDup 2 4 6 8)
theorem t68460_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,4,9,0,3,2] [] [] t68460 = true := by
  decide +kernel
def t68459 : CertTree := (.dual 10000 [(833,p 0x175cb41c420c2105162882),(834,p 0x5d121070e1882)] [])
theorem t68459_ok : checkTreeNode 12 85 10 [1,0,7,6,9,8,4,0,0,3,2] [] [] t68459 = true := by
  decide +kernel
def t68458 : CertTree := (.advance 0 2 t106492)
theorem t68458_ok : checkTreeNode 12 85 10 [1,9,7,6,0,8,4,0,0,3,2] [] [] t68458 = true := by
  dsimp only [t68458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106492_ok]
  decide +kernel
def t68457 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68457_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,4,0,0,3,2] [9] [] t68457 = true := by
  decide +kernel
def t68456 : CertTree := (.conflictDup 3 5 8 11)
theorem t68456_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,4,0,9,3,2] [] [] t68456 = true := by
  decide +kernel
def t68455 : CertTree := (.conflictDup 2 4 6 8)
theorem t68455_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,4,9,0,3,2] [] [] t68455 = true := by
  decide +kernel
def t68454 : CertTree := (.conflictDup 2 4 5 7)
theorem t68454_ok : checkTreeNode 12 85 10 [1,0,7,6,8,9,4,0,0,3,2] [] [] t68454 = true := by
  decide +kernel
def t68453 : CertTree := (.advance 0 2 t106491)
theorem t68453_ok : checkTreeNode 12 85 10 [1,9,7,6,8,0,4,0,0,3,2] [] [] t68453 = true := by
  dsimp only [t68453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106491_ok]
  decide +kernel
def t68452 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t68452_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,4,0,0,3,2] [9] [] t68452 = true := by
  decide +kernel
def t68451 : CertTree := (.branch false t106486 [(4,t106487),(5,t106488),(7,t106489),(8,t106490)])
theorem t68451_ok : checkTreeNode 12 85 10 [1,8,7,6,0,0,4,0,0,3,2] [] [] t68451 = true := by
  dsimp only [t68451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106486_ok,t106487_ok,t106488_ok,t106489_ok,t106490_ok]
  decide +kernel
def t68450 : CertTree := (.branch false t106481 [(2,t106482),(4,t106483),(5,t106484),(7,t106485)])
theorem t68450_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,4,0,9,3,2] [] [] t68450 = true := by
  dsimp only [t68450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106481_ok,t106482_ok,t106483_ok,t106484_ok,t106485_ok]
  decide +kernel
def t68449 : CertTree := (.branch false t106476 [(2,t106477),(4,t106478),(5,t106479),(8,t106480)])
theorem t68449_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,4,9,0,3,2] [] [] t68449 = true := by
  dsimp only [t68449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106476_ok,t106477_ok,t106478_ok,t106479_ok,t106480_ok]
  decide +kernel
def t68448 : CertTree := (.branch false t106471 [(2,t106472),(4,t106473),(7,t106474),(8,t106475)])
theorem t68448_ok : checkTreeNode 12 85 10 [1,7,0,6,0,9,4,0,0,3,2] [] [] t68448 = true := by
  dsimp only [t68448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106471_ok,t106472_ok,t106473_ok,t106474_ok,t106475_ok]
  decide +kernel
def t68447 : CertTree := (.branch false t106466 [(2,t106467),(5,t106468),(7,t106469),(8,t106470)])
theorem t68447_ok : checkTreeNode 12 85 10 [1,7,0,6,9,0,4,0,0,3,2] [] [] t68447 = true := by
  dsimp only [t68447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106466_ok,t106467_ok,t106468_ok,t106469_ok,t106470_ok]
  decide +kernel
def t68446 : CertTree := (.branch false t106461 [(4,t106462),(5,t106463),(7,t106464),(8,t106465)])
theorem t68446_ok : checkTreeNode 12 85 10 [1,7,9,6,0,0,4,0,0,3,2] [] [] t68446 = true := by
  dsimp only [t68446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106461_ok,t106462_ok,t106463_ok,t106464_ok,t106465_ok]
  decide +kernel
def t68445 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t68445_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,4,0,0,3,2] [9] [] t68445 = true := by
  decide +kernel
def t36744 : CertTree := (.conflictDup 5 7 8 10)
theorem t36744_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,4,0,8,3,2] [] [] t36744 = true := by
  decide +kernel
def t36743 : CertTree := (.branch false t68494 [(1,t68495),(2,t68496),(4,t68497),(8,t68498)])
theorem t36743_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,4,8,0,3,2] [] [] t36743 = true := by
  dsimp only [t36743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68494_ok,t68495_ok,t68496_ok,t68497_ok,t68498_ok]
  decide +kernel
def t36742 : CertTree := (.branch false t68489 [(1,t68490),(2,t68491),(7,t68492),(8,t68493)])
theorem t36742_ok : checkTreeNode 12 85 9 [1,0,0,6,8,7,4,0,0,3,2] [] [] t36742 = true := by
  dsimp only [t36742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68489_ok,t68490_ok,t68491_ok,t68492_ok,t68493_ok]
  decide +kernel
def t36741 : CertTree := (.branch false t68484 [(1,t68485),(4,t68486),(7,t68487),(8,t68488)])
theorem t36741_ok : checkTreeNode 12 85 9 [1,0,8,6,0,7,4,0,0,3,2] [] [] t36741 = true := by
  dsimp only [t36741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68484_ok,t68485_ok,t68486_ok,t68487_ok,t68488_ok]
  decide +kernel
def t36740 : CertTree := (.advance 0 2 t68483)
theorem t36740_ok : checkTreeNode 12 85 9 [1,8,0,6,0,7,4,0,0,3,2] [] [] t36740 = true := by
  dsimp only [t36740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68483_ok]
  decide +kernel
def t36739 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t36739_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,4,0,0,3,2] [8] [] t36739 = true := by
  decide +kernel
def t36738 : CertTree := (.conflictDup 3 5 8 11)
theorem t36738_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,4,0,8,3,2] [] [] t36738 = true := by
  decide +kernel
def t36737 : CertTree := (.branch false t68478 [(1,t68479),(2,t68480),(5,t68481),(8,t68482)])
theorem t36737_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,4,8,0,3,2] [] [] t36737 = true := by
  dsimp only [t36737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68478_ok,t68479_ok,t68480_ok,t68481_ok,t68482_ok]
  decide +kernel
def t36736 : CertTree := (.branch false t68473 [(1,t68474),(2,t68475),(7,t68476),(8,t68477)])
theorem t36736_ok : checkTreeNode 12 85 9 [1,0,0,6,7,8,4,0,0,3,2] [] [] t36736 = true := by
  dsimp only [t36736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68473_ok,t68474_ok,t68475_ok,t68476_ok,t68477_ok]
  decide +kernel
def t36735 : CertTree := (.branch false t68468 [(1,t68469),(5,t68470),(7,t68471),(8,t68472)])
theorem t36735_ok : checkTreeNode 12 85 9 [1,0,8,6,7,0,4,0,0,3,2] [] [] t36735 = true := by
  dsimp only [t36735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68468_ok,t68469_ok,t68470_ok,t68471_ok,t68472_ok]
  decide +kernel
def t36734 : CertTree := (.advance 0 2 t68467)
theorem t36734_ok : checkTreeNode 12 85 9 [1,8,0,6,7,0,4,0,0,3,2] [] [] t36734 = true := by
  dsimp only [t36734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68467_ok]
  decide +kernel
def t36733 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36733_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,4,0,0,3,2] [8] [] t36733 = true := by
  decide +kernel
def t36732 : CertTree := (.conflictDup 2 4 8 11)
theorem t36732_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,4,0,8,3,2] [] [] t36732 = true := by
  decide +kernel
def t36731 : CertTree := (.branch false t68462 [(1,t68463),(4,t68464),(5,t68465),(8,t68466)])
theorem t36731_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,4,8,0,3,2] [] [] t36731 = true := by
  dsimp only [t36731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68462_ok,t68463_ok,t68464_ok,t68465_ok,t68466_ok]
  decide +kernel
def t36730 : CertTree := (.branch false t68457 [(1,t68458),(4,t68459),(7,t68460),(8,t68461)])
theorem t36730_ok : checkTreeNode 12 85 9 [1,0,7,6,0,8,4,0,0,3,2] [] [] t36730 = true := by
  dsimp only [t36730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68457_ok,t68458_ok,t68459_ok,t68460_ok,t68461_ok]
  decide +kernel
def t36729 : CertTree := (.branch false t68452 [(1,t68453),(5,t68454),(7,t68455),(8,t68456)])
theorem t36729_ok : checkTreeNode 12 85 9 [1,0,7,6,8,0,4,0,0,3,2] [] [] t36729 = true := by
  dsimp only [t36729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68452_ok,t68453_ok,t68454_ok,t68455_ok,t68456_ok]
  decide +kernel
def t36728 : CertTree := (.advance 0 2 t68451)
theorem t36728_ok : checkTreeNode 12 85 9 [1,8,7,6,0,0,4,0,0,3,2] [] [] t36728 = true := by
  dsimp only [t36728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68451_ok]
  decide +kernel
def t36727 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36727_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,4,0,0,3,2] [8] [] t36727 = true := by
  decide +kernel
def t36726 : CertTree := (.branch false t68445 [(2,t68446),(4,t68447),(5,t68448),(7,t68449),(8,t68450)])
theorem t36726_ok : checkTreeNode 12 85 9 [1,7,0,6,0,0,4,0,0,3,2] [] [] t36726 = true := by
  dsimp only [t36726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68445_ok,t68446_ok,t68447_ok,t68448_ok,t68449_ok,t68450_ok]
  decide +kernel
def t18549 : CertTree := (.branch false t36739 [(1,t36740),(2,t36741),(4,t36742),(7,t36743),(8,t36744)])
theorem t18549_ok : checkTreeNode 12 85 8 [1,0,0,6,0,7,4,0,0,3,2] [] [] t18549 = true := by
  dsimp only [t18549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36739_ok,t36740_ok,t36741_ok,t36742_ok,t36743_ok,t36744_ok]
  decide +kernel
def t18548 : CertTree := (.branch false t36733 [(1,t36734),(2,t36735),(5,t36736),(7,t36737),(8,t36738)])
theorem t18548_ok : checkTreeNode 12 85 8 [1,0,0,6,7,0,4,0,0,3,2] [] [] t18548 = true := by
  dsimp only [t18548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36733_ok,t36734_ok,t36735_ok,t36736_ok,t36737_ok,t36738_ok]
  decide +kernel
def t18547 : CertTree := (.branch false t36727 [(1,t36728),(4,t36729),(5,t36730),(7,t36731),(8,t36732)])
theorem t18547_ok : checkTreeNode 12 85 8 [1,0,7,6,0,0,4,0,0,3,2] [] [] t18547 = true := by
  dsimp only [t18547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36727_ok,t36728_ok,t36729_ok,t36730_ok,t36731_ok,t36732_ok]
  decide +kernel
def t18546 : CertTree := (.advance 0 2 t36726)
theorem t18546_ok : checkTreeNode 12 85 8 [1,7,0,6,0,0,4,0,0,3,2] [] [] t18546 = true := by
  dsimp only [t18546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36726_ok]
  decide +kernel
end Pure12L85
