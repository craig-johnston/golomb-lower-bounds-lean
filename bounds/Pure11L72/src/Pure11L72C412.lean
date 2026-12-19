import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230352 : CertTree := (.conflictDup 2 4 7 10)
theorem t230352_ok : checkTreeNode 11 72 19 [1,6,18,2,9,4,10,12,5,3] [16] [] t230352 = true := by
  decide +kernel
def t230351 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230351_ok : checkTreeNode 11 72 19 [1,6,0,2,9,4,10,12,5,3] [18,16] [] t230351 = true := by
  decide +kernel
def t229879 : CertTree := (.branch false t230351 [(2,t230352)])
theorem t229879_ok : checkTreeNode 11 72 18 [1,6,0,2,9,4,10,12,5,3] [16] [] t229879 = true := by
  dsimp only [t229879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230351_ok,t230352_ok]
  decide +kernel
def t228576 : CertTree := (.conflictDup 2 5 6 9)
theorem t228576_ok : checkTreeNode 11 72 17 [1,6,16,2,9,4,10,12,5,3] [] [] t228576 = true := by
  decide +kernel
def t228575 : CertTree := (.advance 7 9 t229879)
theorem t228575_ok : checkTreeNode 11 72 17 [1,6,0,2,9,4,10,12,5,3] [16] [] t228575 = true := by
  dsimp only [t228575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229879_ok]
  decide +kernel
def t226024 : CertTree := (.branch false t228575 [(2,t228576)])
theorem t226024_ok : checkTreeNode 11 72 16 [1,6,0,2,9,4,10,12,5,3] [] [] t226024 = true := by
  dsimp only [t226024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228575_ok,t228576_ok]
  decide +kernel
def t220717 : CertTree := (.advance 3 6 t226024)
theorem t220717_ok : checkTreeNode 11 72 15 [1,6,0,2,9,4,10,12,5,3] [] [] t220717 = true := by
  dsimp only [t220717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226024_ok]
  decide +kernel
def t208626 : CertTree := (.conflictDup 4 6 6 10)
theorem t208626_ok : checkTreeNode 11 72 14 [1,5,0,2,9,13,4,8,7,3] [] [] t208626 = true := by
  decide +kernel
def t208625 : CertTree := (.conflictDup 1 3 7 10)
theorem t208625_ok : checkTreeNode 11 72 14 [1,5,13,2,9,0,4,8,7,3] [] [] t208625 = true := by
  decide +kernel
def t208624 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208624_ok : checkTreeNode 11 72 14 [1,5,0,2,9,0,4,8,7,3] [13] [] t208624 = true := by
  decide +kernel
def t208623 : CertTree := (.conflictDup 3 7 7 10)
theorem t208623_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,4,13,7,3] [] [] t208623 = true := by
  decide +kernel
def t208622 : CertTree := (.conflictDup 0 4 4 7)
theorem t208622_ok : checkTreeNode 11 72 14 [1,5,13,2,9,8,4,0,7,3] [] [] t208622 = true := by
  decide +kernel
def t208621 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t208621_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,4,0,7,3] [13] [] t208621 = true := by
  decide +kernel
def t208620 : CertTree := (.conflictDup 0 4 6 8)
theorem t208620_ok : checkTreeNode 11 72 14 [1,5,9,2,0,8,4,13,7,3] [] [] t208620 = true := by
  decide +kernel
def t208619 : CertTree := (.conflictDup 0 3 3 5)
theorem t208619_ok : checkTreeNode 11 72 14 [1,5,9,2,13,8,4,0,7,3] [] [] t208619 = true := by
  decide +kernel
def t208618 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208618_ok : checkTreeNode 11 72 14 [1,5,9,2,0,8,4,0,7,3] [13] [] t208618 = true := by
  decide +kernel
def t208617 : CertTree := (.conflictDup 3 6 6 10)
theorem t208617_ok : checkTreeNode 11 72 14 [1,5,0,2,8,13,4,7,9,3] [] [] t208617 = true := by
  decide +kernel
def t208616 : CertTree := (.conflictDup 0 3 7 10)
theorem t208616_ok : checkTreeNode 11 72 14 [1,5,13,2,8,0,4,7,9,3] [] [] t208616 = true := by
  decide +kernel
def t208615 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208615_ok : checkTreeNode 11 72 14 [1,5,0,2,8,0,4,7,9,3] [13] [] t208615 = true := by
  decide +kernel
def t208614 : CertTree := (.conflictDup 3 6 6 8)
theorem t208614_ok : checkTreeNode 11 72 14 [1,5,0,2,8,7,4,13,9,3] [] [] t208614 = true := by
  decide +kernel
def t208613 : CertTree := (.conflictDup 0 3 4 7)
theorem t208613_ok : checkTreeNode 11 72 14 [1,5,13,2,8,7,4,0,9,3] [] [] t208613 = true := by
  decide +kernel
def t208612 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208612_ok : checkTreeNode 11 72 14 [1,5,0,2,8,7,4,0,9,3] [13] [] t208612 = true := by
  decide +kernel
def t208611 : CertTree := (.conflictDup 0 4 7 10)
theorem t208611_ok : checkTreeNode 11 72 14 [1,11,7,2,0,4,6,13,5,3] [] [] t208611 = true := by
  decide +kernel
def t208610 : CertTree := (.conflictDup 0 3 3 6)
theorem t208610_ok : checkTreeNode 11 72 14 [1,11,7,2,13,4,6,0,5,3] [] [] t208610 = true := by
  decide +kernel
def t208609 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t208609_ok : checkTreeNode 11 72 14 [1,11,7,2,0,4,6,0,5,3] [13] [] t208609 = true := by
  decide +kernel
def t208608 : CertTree := (.advance 5 7 t220717)
theorem t208608_ok : checkTreeNode 11 72 14 [1,6,0,2,9,4,10,12,5,3] [] [] t208608 = true := by
  dsimp only [t208608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220717_ok]
  decide +kernel
def t208607 : CertTree := (.conflictDup 0 3 6 8)
theorem t208607_ok : checkTreeNode 11 72 14 [1,7,10,2,0,4,13,5,6,3] [] [] t208607 = true := by
  decide +kernel
def t208606 : CertTree := (.conflictDup 1 3 4 6)
theorem t208606_ok : checkTreeNode 11 72 14 [1,7,10,2,13,4,0,5,6,3] [] [] t208606 = true := by
  decide +kernel
def t208605 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t208605_ok : checkTreeNode 11 72 14 [1,7,10,2,0,4,0,5,6,3] [13] [] t208605 = true := by
  decide +kernel
def t185720 : CertTree := (.branch false t208624 [(2,t208625),(5,t208626)])
theorem t185720_ok : checkTreeNode 11 72 13 [1,5,0,2,9,0,4,8,7,3] [] [] t185720 = true := by
  dsimp only [t185720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208624_ok,t208625_ok,t208626_ok]
  decide +kernel
def t185719 : CertTree := (.branch false t208621 [(2,t208622),(7,t208623)])
theorem t185719_ok : checkTreeNode 11 72 13 [1,5,0,2,9,8,4,0,7,3] [] [] t185719 = true := by
  dsimp only [t185719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208621_ok,t208622_ok,t208623_ok]
  decide +kernel
def t185718 : CertTree := (.branch false t208618 [(4,t208619),(7,t208620)])
theorem t185718_ok : checkTreeNode 11 72 13 [1,5,9,2,0,8,4,0,7,3] [] [] t185718 = true := by
  dsimp only [t185718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208618_ok,t208619_ok,t208620_ok]
  decide +kernel
def t185717 : CertTree := (.branch false t208615 [(2,t208616),(5,t208617)])
theorem t185717_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,4,7,9,3] [] [] t185717 = true := by
  dsimp only [t185717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208615_ok,t208616_ok,t208617_ok]
  decide +kernel
def t185716 : CertTree := (.conflictDup 3 6 7 9)
theorem t185716_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,4,7,12,3] [] [] t185716 = true := by
  decide +kernel
def t185715 : CertTree := (.conflictDup 0 4 5 8)
theorem t185715_ok : checkTreeNode 11 72 13 [1,5,12,2,8,9,4,7,0,3] [] [] t185715 = true := by
  decide +kernel
def t185714 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t185714_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,4,7,0,3] [12] [] t185714 = true := by
  decide +kernel
def t185713 : CertTree := (.branch false t208612 [(2,t208613),(7,t208614)])
theorem t185713_ok : checkTreeNode 11 72 13 [1,5,0,2,8,7,4,0,9,3] [] [] t185713 = true := by
  dsimp only [t185713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208612_ok,t208613_ok,t208614_ok]
  decide +kernel
def t185712 : CertTree := (.conflictDup 4 6 8 10)
theorem t185712_ok : checkTreeNode 11 72 13 [1,5,0,2,8,7,4,9,12,3] [] [] t185712 = true := by
  decide +kernel
def t185711 : CertTree := (.conflictDup 0 4 5 8)
theorem t185711_ok : checkTreeNode 11 72 13 [1,5,12,2,8,7,4,9,0,3] [] [] t185711 = true := by
  decide +kernel
def t185710 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t185710_ok : checkTreeNode 11 72 13 [1,5,0,2,8,7,4,9,0,3] [12] [] t185710 = true := by
  decide +kernel
def t185709 : CertTree := (.conflictDup 3 6 7 10)
theorem t185709_ok : checkTreeNode 11 72 13 [1,5,0,2,7,12,4,10,8,3] [] [] t185709 = true := by
  decide +kernel
def t185708 : CertTree := (.conflictDup 2 5 7 10)
theorem t185708_ok : checkTreeNode 11 72 13 [1,5,12,2,7,0,4,10,8,3] [] [] t185708 = true := by
  decide +kernel
def t185707 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185707_ok : checkTreeNode 11 72 13 [1,5,0,2,7,0,4,10,8,3] [12] [] t185707 = true := by
  decide +kernel
def t185706 : CertTree := (.conflictDup 3 7 7 10)
theorem t185706_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,4,12,8,3] [] [] t185706 = true := by
  decide +kernel
def t185705 : CertTree := (.conflictDup 2 4 5 7)
theorem t185705_ok : checkTreeNode 11 72 13 [1,5,12,2,7,10,4,0,8,3] [] [] t185705 = true := by
  decide +kernel
def t185704 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t185704_ok : checkTreeNode 11 72 13 [1,5,0,2,7,10,4,0,8,3] [12] [] t185704 = true := by
  decide +kernel
def t185703 : CertTree := (.conflictDup 4 6 7 9)
theorem t185703_ok : checkTreeNode 11 72 13 [1,0,7,2,12,4,6,11,5,3] [] [] t185703 = true := by
  decide +kernel
def t185702 : CertTree := (.conflictDup 1 3 7 10)
theorem t185702_ok : checkTreeNode 11 72 13 [1,12,7,2,0,4,6,11,5,3] [] [] t185702 = true := by
  decide +kernel
def t185701 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185701_ok : checkTreeNode 11 72 13 [1,0,7,2,0,4,6,11,5,3] [12] [] t185701 = true := by
  decide +kernel
def t185700 : CertTree := (.conflictDup 2 5 7 10)
theorem t185700_ok : checkTreeNode 11 72 13 [1,0,7,2,11,4,6,12,5,3] [] [] t185700 = true := by
  decide +kernel
def t185699 : CertTree := (.conflictDup 1 4 4 7)
theorem t185699_ok : checkTreeNode 11 72 13 [1,12,7,2,11,4,6,0,5,3] [] [] t185699 = true := by
  decide +kernel
def t185698 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t185698_ok : checkTreeNode 11 72 13 [1,0,7,2,11,4,6,0,5,3] [12] [] t185698 = true := by
  decide +kernel
def t185697 : CertTree := (.branch false t208609 [(4,t208610),(7,t208611)])
theorem t185697_ok : checkTreeNode 11 72 13 [1,11,7,2,0,4,6,0,5,3] [] [] t185697 = true := by
  dsimp only [t185697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208609_ok,t208610_ok,t208611_ok]
  decide +kernel
def t185696 : CertTree := (.advance 4 6 t208608)
theorem t185696_ok : checkTreeNode 11 72 13 [1,6,0,2,9,4,10,12,5,3] [] [] t185696 = true := by
  dsimp only [t185696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208608_ok]
  decide +kernel
def t185695 : CertTree := (.conflictDup 2 4 5 7)
theorem t185695_ok : checkTreeNode 11 72 13 [1,6,12,2,9,4,10,0,5,3] [] [] t185695 = true := by
  decide +kernel
def t185694 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t185694_ok : checkTreeNode 11 72 13 [1,6,0,2,9,4,10,0,5,3] [12] [] t185694 = true := by
  decide +kernel
def t185693 : CertTree := (.conflictDup 1 4 7 9)
theorem t185693_ok : checkTreeNode 11 72 13 [1,6,9,2,0,4,10,12,5,3] [] [] t185693 = true := by
  decide +kernel
def t185692 : CertTree := (.conflictDup 3 5 5 7)
theorem t185692_ok : checkTreeNode 11 72 13 [1,6,9,2,12,4,10,0,5,3] [] [] t185692 = true := by
  decide +kernel
def t185691 : CertTree := (.dual 10000 [(385,p 0x15290712830f1ca40e51852882942),(1153,p 0x54941c420c3462902946)] [])
theorem t185691_ok : checkTreeNode 11 72 13 [1,6,9,2,0,4,10,0,5,3] [12] [] t185691 = true := by
  decide +kernel
def t185690 : CertTree := (.branch false t208605 [(4,t208606),(6,t208607)])
theorem t185690_ok : checkTreeNode 11 72 13 [1,7,10,2,0,4,0,5,6,3] [] [] t185690 = true := by
  dsimp only [t185690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208605_ok,t208606_ok,t208607_ok]
  decide +kernel
def t154126 : CertTree := (.conflictDup 3 6 6 10)
theorem t154126_ok : checkTreeNode 11 72 12 [1,5,0,2,11,9,4,8,7,3] [] [] t154126 = true := by
  decide +kernel
def t154125 : CertTree := (.conflictDup 1 4 7 10)
theorem t154125_ok : checkTreeNode 11 72 12 [1,5,11,2,0,9,4,8,7,3] [] [] t154125 = true := by
  decide +kernel
def t154124 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t154124_ok : checkTreeNode 11 72 12 [1,5,0,2,0,9,4,8,7,3] [11] [] t154124 = true := by
  decide +kernel
def t154123 : CertTree := (.advance 6 8 t185720)
theorem t154123_ok : checkTreeNode 11 72 12 [1,5,0,2,9,0,4,8,7,3] [] [] t154123 = true := by
  dsimp only [t154123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185720_ok]
  decide +kernel
def t154122 : CertTree := (.conflictDup 4 6 7 10)
theorem t154122_ok : checkTreeNode 11 72 12 [1,5,0,2,11,8,4,9,7,3] [] [] t154122 = true := by
  decide +kernel
def t154121 : CertTree := (.conflictDup 0 4 7 10)
theorem t154121_ok : checkTreeNode 11 72 12 [1,5,11,2,0,8,4,9,7,3] [] [] t154121 = true := by
  decide +kernel
def t154120 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t154120_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,4,9,7,3] [11] [] t154120 = true := by
  decide +kernel
def t154119 : CertTree := (.advance 5 7 t185719)
theorem t154119_ok : checkTreeNode 11 72 12 [1,5,0,2,9,8,4,0,7,3] [] [] t154119 = true := by
  dsimp only [t154119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185719_ok]
  decide +kernel
def t154118 : CertTree := (.advance 5 7 t185718)
theorem t154118_ok : checkTreeNode 11 72 12 [1,5,9,2,0,8,4,0,7,3] [] [] t154118 = true := by
  dsimp only [t154118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185718_ok]
  decide +kernel
def t154117 : CertTree := (.advance 8 10 t185717)
theorem t154117_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,4,7,9,3] [] [] t154117 = true := by
  dsimp only [t154117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185717_ok]
  decide +kernel
def t154116 : CertTree := (.branch false t185714 [(2,t185715),(8,t185716)])
theorem t154116_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,4,7,0,3] [] [] t154116 = true := by
  dsimp only [t154116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185714_ok,t185715_ok,t185716_ok]
  decide +kernel
def t154115 : CertTree := (.advance 8 10 t185713)
theorem t154115_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,4,0,9,3] [] [] t154115 = true := by
  dsimp only [t154115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185713_ok]
  decide +kernel
def t154114 : CertTree := (.branch false t185710 [(2,t185711),(8,t185712)])
theorem t154114_ok : checkTreeNode 11 72 12 [1,5,0,2,8,7,4,9,0,3] [] [] t154114 = true := by
  dsimp only [t154114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185710_ok,t185711_ok,t185712_ok]
  decide +kernel
def t154113 : CertTree := (.branch false t185707 [(2,t185708),(5,t185709)])
theorem t154113_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,4,10,8,3] [] [] t154113 = true := by
  dsimp only [t154113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185707_ok,t185708_ok,t185709_ok]
  decide +kernel
def t154112 : CertTree := (.branch false t185704 [(2,t185705),(7,t185706)])
theorem t154112_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,4,0,8,3] [] [] t154112 = true := by
  dsimp only [t154112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185704_ok,t185705_ok,t185706_ok]
  decide +kernel
def t154111 : CertTree := (.conflictDup 4 6 7 9)
theorem t154111_ok : checkTreeNode 11 72 12 [1,5,0,2,7,11,4,8,10,3] [] [] t154111 = true := by
  decide +kernel
def t154110 : CertTree := (.conflictDup 2 4 8 10)
theorem t154110_ok : checkTreeNode 11 72 12 [1,5,11,2,7,0,4,8,10,3] [] [] t154110 = true := by
  decide +kernel
def t154109 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t154109_ok : checkTreeNode 11 72 12 [1,5,0,2,7,0,4,8,10,3] [11] [] t154109 = true := by
  decide +kernel
def t154108 : CertTree := (.conflictDup 5 7 8 10)
theorem t154108_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,4,8,11,3] [] [] t154108 = true := by
  decide +kernel
def t154107 : CertTree := (.conflictDup 0 3 4 6)
theorem t154107_ok : checkTreeNode 11 72 12 [1,5,11,2,7,10,4,8,0,3] [] [] t154107 = true := by
  decide +kernel
def t154106 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154106_ok : checkTreeNode 11 72 12 [1,5,0,2,7,10,4,8,0,3] [11] [] t154106 = true := by
  decide +kernel
def t154105 : CertTree := (.conflictDup 3 7 7 9)
theorem t154105_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,4,11,10,3] [] [] t154105 = true := by
  decide +kernel
def t154104 : CertTree := (.conflictDup 2 4 8 10)
theorem t154104_ok : checkTreeNode 11 72 12 [1,5,11,2,7,8,4,0,10,3] [] [] t154104 = true := by
  decide +kernel
def t154103 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t154103_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,4,0,10,3] [11] [] t154103 = true := by
  decide +kernel
def t154102 : CertTree := (.conflictDup 6 8 8 10)
theorem t154102_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,4,10,11,3] [] [] t154102 = true := by
  decide +kernel
def t154101 : CertTree := (.conflictDup 0 4 4 7)
theorem t154101_ok : checkTreeNode 11 72 12 [1,5,11,2,7,8,4,10,0,3] [] [] t154101 = true := by
  decide +kernel
def t154100 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154100_ok : checkTreeNode 11 72 12 [1,5,0,2,7,8,4,10,0,3] [11] [] t154100 = true := by
  decide +kernel
def t154099 : CertTree := (.branch false t185701 [(1,t185702),(4,t185703)])
theorem t154099_ok : checkTreeNode 11 72 12 [1,0,7,2,0,4,6,11,5,3] [] [] t154099 = true := by
  dsimp only [t154099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185701_ok,t185702_ok,t185703_ok]
  decide +kernel
def t154098 : CertTree := (.branch false t185698 [(1,t185699),(7,t185700)])
theorem t154098_ok : checkTreeNode 11 72 12 [1,0,7,2,11,4,6,0,5,3] [] [] t154098 = true := by
  dsimp only [t154098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185698_ok,t185699_ok,t185700_ok]
  decide +kernel
def t154097 : CertTree := (.advance 0 2 t185697)
theorem t154097_ok : checkTreeNode 11 72 12 [1,11,7,2,0,4,6,0,5,3] [] [] t154097 = true := by
  dsimp only [t154097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185697_ok]
  decide +kernel
def t154096 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t154096_ok : checkTreeNode 11 72 12 [1,0,7,2,0,4,6,0,5,3] [11] [] t154096 = true := by
  decide +kernel
def t154095 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t154095_ok : checkTreeNode 11 72 12 [1,6,0,2,0,4,11,9,5,3] [10] [] t154095 = true := by
  decide +kernel
def t154094 : CertTree := (.conflictDup 3 6 7 10)
theorem t154094_ok : checkTreeNode 11 72 12 [1,6,0,2,11,4,0,9,5,3] [10] [] t154094 = true := by
  decide +kernel
def t154093 : CertTree := (.conflictDup 1 3 7 10)
theorem t154093_ok : checkTreeNode 11 72 12 [1,6,11,2,0,4,0,9,5,3] [10] [] t154093 = true := by
  decide +kernel
def t154092 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154092_ok : checkTreeNode 11 72 12 [1,6,0,2,0,4,0,9,5,3] [11,10] [] t154092 = true := by
  decide +kernel
def t154091 : CertTree := (.conflictDup 4 6 7 9)
theorem t154091_ok : checkTreeNode 11 72 12 [1,6,0,2,11,4,9,10,5,3] [] [] t154091 = true := by
  decide +kernel
def t154090 : CertTree := (.conflictDup 0 3 7 10)
theorem t154090_ok : checkTreeNode 11 72 12 [1,6,11,2,0,4,9,10,5,3] [] [] t154090 = true := by
  decide +kernel
def t154089 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t154089_ok : checkTreeNode 11 72 12 [1,6,0,2,0,4,9,10,5,3] [11] [] t154089 = true := by
  decide +kernel
def t154088 : CertTree := (.conflictDup 3 6 7 9)
theorem t154088_ok : checkTreeNode 11 72 12 [1,6,0,2,10,4,9,11,5,3] [] [] t154088 = true := by
  decide +kernel
def t154087 : CertTree := (.conflictDup 2 4 5 7)
theorem t154087_ok : checkTreeNode 11 72 12 [1,6,11,2,10,4,9,0,5,3] [] [] t154087 = true := by
  decide +kernel
def t154086 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c418820c2),(1,p 0x842018c6)] [])
theorem t154086_ok : checkTreeNode 11 72 12 [1,6,0,2,10,4,9,0,5,3] [11] [] t154086 = true := by
  decide +kernel
def t154085 : CertTree := (.conflictDup 0 4 7 10)
theorem t154085_ok : checkTreeNode 11 72 12 [1,6,10,2,0,4,9,11,5,3] [] [] t154085 = true := by
  decide +kernel
def t154084 : CertTree := (.conflictDup 3 5 5 7)
theorem t154084_ok : checkTreeNode 11 72 12 [1,6,10,2,11,4,9,0,5,3] [] [] t154084 = true := by
  decide +kernel
def t154083 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t154083_ok : checkTreeNode 11 72 12 [1,6,10,2,0,4,9,0,5,3] [11] [] t154083 = true := by
  decide +kernel
def t154082 : CertTree := (.branch false t185694 [(2,t185695),(7,t185696)])
theorem t154082_ok : checkTreeNode 11 72 12 [1,6,0,2,9,4,10,0,5,3] [] [] t154082 = true := by
  dsimp only [t154082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185694_ok,t185695_ok,t185696_ok]
  decide +kernel
def t154081 : CertTree := (.branch false t185691 [(4,t185692),(7,t185693)])
theorem t154081_ok : checkTreeNode 11 72 12 [1,6,9,2,0,4,10,0,5,3] [] [] t154081 = true := by
  dsimp only [t154081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185691_ok,t185692_ok,t185693_ok]
  decide +kernel
def t154080 : CertTree := (.conflictDup 5 7 7 9)
theorem t154080_ok : checkTreeNode 11 72 12 [1,6,0,2,0,4,11,10,5,3] [9] [] t154080 = true := by
  decide +kernel
def t154079 : CertTree := (.conflictDup 4 6 7 9)
theorem t154079_ok : checkTreeNode 11 72 12 [1,6,0,2,11,4,0,10,5,3] [9] [] t154079 = true := by
  decide +kernel
def t154078 : CertTree := (.conflictDup 0 3 7 10)
theorem t154078_ok : checkTreeNode 11 72 12 [1,6,11,2,0,4,0,10,5,3] [9] [] t154078 = true := by
  decide +kernel
def t154077 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154077_ok : checkTreeNode 11 72 12 [1,6,0,2,0,4,0,10,5,3] [11,9] [] t154077 = true := by
  decide +kernel
def t154076 : CertTree := (.advance 2 4 t185690)
theorem t154076_ok : checkTreeNode 11 72 12 [1,7,10,2,0,4,0,5,6,3] [] [] t154076 = true := by
  dsimp only [t154076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185690_ok]
  decide +kernel
def t116447 : CertTree := (.branch false t154124 [(2,t154125),(4,t154126)])
theorem t116447_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,4,8,7,3] [] [] t116447 = true := by
  dsimp only [t116447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154124_ok,t154125_ok,t154126_ok]
  decide +kernel
def t116446 : CertTree := (.advance 3 5 t154123)
theorem t116446_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,4,8,7,3] [] [] t116446 = true := by
  dsimp only [t116446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154123_ok]
  decide +kernel
def t116445 : CertTree := (.branch false t154120 [(2,t154121),(4,t154122)])
theorem t116445_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,4,9,7,3] [] [] t116445 = true := by
  dsimp only [t116445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154120_ok,t154121_ok,t154122_ok]
  decide +kernel
def t116444 : CertTree := (.advance 3 5 t154119)
theorem t116444_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,4,0,7,3] [] [] t116444 = true := by
  dsimp only [t116444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154119_ok]
  decide +kernel
def t116443 : CertTree := (.advance 2 4 t154118)
theorem t116443_ok : checkTreeNode 11 72 11 [1,5,9,2,0,8,4,0,7,3] [] [] t116443 = true := by
  dsimp only [t116443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154118_ok]
  decide +kernel
def t116442 : CertTree := (.advance 6 8 t154117)
theorem t116442_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,4,7,9,3] [] [] t116442 = true := by
  dsimp only [t116442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154117_ok]
  decide +kernel
def t116441 : CertTree := (.advance 6 8 t154116)
theorem t116441_ok : checkTreeNode 11 72 11 [1,5,0,2,8,9,4,7,0,3] [] [] t116441 = true := by
  dsimp only [t116441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154116_ok]
  decide +kernel
def t116440 : CertTree := (.advance 5 7 t154115)
theorem t116440_ok : checkTreeNode 11 72 11 [1,5,0,2,8,7,4,0,9,3] [] [] t116440 = true := by
  dsimp only [t116440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154115_ok]
  decide +kernel
def t116439 : CertTree := (.advance 5 7 t154114)
theorem t116439_ok : checkTreeNode 11 72 11 [1,5,0,2,8,7,4,9,0,3] [] [] t116439 = true := by
  dsimp only [t116439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154114_ok]
  decide +kernel
def t116438 : CertTree := (.advance 8 10 t154113)
theorem t116438_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,4,10,8,3] [] [] t116438 = true := by
  dsimp only [t116438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154113_ok]
  decide +kernel
def t116437 : CertTree := (.advance 8 10 t154112)
theorem t116437_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,4,0,8,3] [] [] t116437 = true := by
  dsimp only [t116437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154112_ok]
  decide +kernel
def t116436 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t116436_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,4,0,8,3] [] [] t116436 = true := by
  decide +kernel
def t116435 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t116435_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,4,0,8,3] [10] [] t116435 = true := by
  decide +kernel
def t116434 : CertTree := (.branch false t154109 [(2,t154110),(5,t154111)])
theorem t116434_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,4,8,10,3] [] [] t116434 = true := by
  dsimp only [t116434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154109_ok,t154110_ok,t154111_ok]
  decide +kernel
def t116433 : CertTree := (.branch false t154106 [(2,t154107),(8,t154108)])
theorem t116433_ok : checkTreeNode 11 72 11 [1,5,0,2,7,10,4,8,0,3] [] [] t116433 = true := by
  dsimp only [t116433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154106_ok,t154107_ok,t154108_ok]
  decide +kernel
def t116432 : CertTree := (.conflictDup 2 4 6 8)
theorem t116432_ok : checkTreeNode 11 72 11 [1,5,10,2,7,0,4,8,0,3] [] [] t116432 = true := by
  decide +kernel
def t116431 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116431_ok : checkTreeNode 11 72 11 [1,5,0,2,7,0,4,8,0,3] [10] [] t116431 = true := by
  decide +kernel
def t116430 : CertTree := (.branch false t154103 [(2,t154104),(7,t154105)])
theorem t116430_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,4,0,10,3] [] [] t116430 = true := by
  dsimp only [t116430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154103_ok,t154104_ok,t154105_ok]
  decide +kernel
def t116429 : CertTree := (.branch false t154100 [(2,t154101),(8,t154102)])
theorem t116429_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,4,10,0,3] [] [] t116429 = true := by
  dsimp only [t116429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154100_ok,t154101_ok,t154102_ok]
  decide +kernel
def t116428 : CertTree := (.conflictDup 2 4 5 7)
theorem t116428_ok : checkTreeNode 11 72 11 [1,5,10,2,7,8,4,0,0,3] [] [] t116428 = true := by
  decide +kernel
def t116427 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t116427_ok : checkTreeNode 11 72 11 [1,5,0,2,7,8,4,0,0,3] [10] [] t116427 = true := by
  decide +kernel
def t116426 : CertTree := (.conflictDup 5 7 7 10)
theorem t116426_ok : checkTreeNode 11 72 11 [1,0,7,2,0,4,10,6,5,3] [] [] t116426 = true := by
  decide +kernel
def t116425 : CertTree := (.conflictDup 4 6 7 10)
theorem t116425_ok : checkTreeNode 11 72 11 [1,0,7,2,10,4,0,6,5,3] [] [] t116425 = true := by
  decide +kernel
def t116424 : CertTree := (.conflictDup 0 2 7 9)
theorem t116424_ok : checkTreeNode 11 72 11 [1,10,7,2,0,4,0,6,5,3] [] [] t116424 = true := by
  decide +kernel
def t116423 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t116423_ok : checkTreeNode 11 72 11 [1,0,7,2,0,4,0,6,5,3] [10] [] t116423 = true := by
  decide +kernel
def t116422 : CertTree := (.branch false t154096 [(1,t154097),(4,t154098),(7,t154099)])
theorem t116422_ok : checkTreeNode 11 72 11 [1,0,7,2,0,4,6,0,5,3] [] [] t116422 = true := by
  dsimp only [t116422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154096_ok,t154097_ok,t154098_ok,t154099_ok]
  decide +kernel
def t116421 : CertTree := (.conflictDup 5 7 7 9)
theorem t116421_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,10,9,5,3] [] [] t116421 = true := by
  decide +kernel
def t116420 : CertTree := (.conflictDup 4 6 7 9)
theorem t116420_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,0,9,5,3] [] [] t116420 = true := by
  decide +kernel
def t116419 : CertTree := (.conflictDup 0 3 7 10)
theorem t116419_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,0,9,5,3] [] [] t116419 = true := by
  decide +kernel
def t116418 : CertTree := (.branch false t154092 [(2,t154093),(4,t154094),(6,t154095)])
theorem t116418_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,0,9,5,3] [10] [] t116418 = true := by
  dsimp only [t116418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154092_ok,t154093_ok,t154094_ok,t154095_ok]
  decide +kernel
def t116417 : CertTree := (.branch false t154089 [(2,t154090),(4,t154091)])
theorem t116417_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,9,10,5,3] [] [] t116417 = true := by
  dsimp only [t116417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154089_ok,t154090_ok,t154091_ok]
  decide +kernel
def t116416 : CertTree := (.branch false t154086 [(2,t154087),(7,t154088)])
theorem t116416_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,9,0,5,3] [] [] t116416 = true := by
  dsimp only [t116416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154086_ok,t154087_ok,t154088_ok]
  decide +kernel
def t116415 : CertTree := (.branch false t154083 [(4,t154084),(7,t154085)])
theorem t116415_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,9,0,5,3] [] [] t116415 = true := by
  dsimp only [t116415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154083_ok,t154084_ok,t154085_ok]
  decide +kernel
def t116414 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t116414_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,9,0,5,3] [10] [] t116414 = true := by
  decide +kernel
def t116413 : CertTree := (.conflictDup 3 6 7 9)
theorem t116413_ok : checkTreeNode 11 72 11 [1,6,0,2,9,4,0,10,5,3] [] [] t116413 = true := by
  decide +kernel
def t116412 : CertTree := (.advance 3 5 t154082)
theorem t116412_ok : checkTreeNode 11 72 11 [1,6,0,2,9,4,10,0,5,3] [] [] t116412 = true := by
  dsimp only [t116412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154082_ok]
  decide +kernel
def t116411 : CertTree := (.dual 9 [(1,p 0x2a990730739439c8),(1,p 0xa9e39cc)] [])
theorem t116411_ok : checkTreeNode 11 72 11 [1,6,10,2,9,4,0,0,5,3] [] [] t116411 = true := by
  decide +kernel
def t116410 : CertTree := (.dual 9 [(1,p 0x2a990730739439c82c418820c2),(1,p 0x153c739820c6)] [])
theorem t116410_ok : checkTreeNode 11 72 11 [1,6,0,2,9,4,0,0,5,3] [10] [] t116410 = true := by
  decide +kernel
def t116409 : CertTree := (.conflictDup 0 4 7 10)
theorem t116409_ok : checkTreeNode 11 72 11 [1,6,9,2,0,4,0,10,5,3] [] [] t116409 = true := by
  decide +kernel
def t116408 : CertTree := (.advance 2 4 t154081)
theorem t116408_ok : checkTreeNode 11 72 11 [1,6,9,2,0,4,10,0,5,3] [] [] t116408 = true := by
  dsimp only [t116408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154081_ok]
  decide +kernel
def t116407 : CertTree := (.conflictDup 0 3 3 6)
theorem t116407_ok : checkTreeNode 11 72 11 [1,6,9,2,10,4,0,0,5,3] [] [] t116407 = true := by
  decide +kernel
def t116406 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t116406_ok : checkTreeNode 11 72 11 [1,6,9,2,0,4,0,0,5,3] [10] [] t116406 = true := by
  decide +kernel
def t116405 : CertTree := (.branch false t154077 [(2,t154078),(4,t154079),(6,t154080)])
theorem t116405_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,0,10,5,3] [9] [] t116405 = true := by
  dsimp only [t116405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154077_ok,t154078_ok,t154079_ok,t154080_ok]
  decide +kernel
def t116404 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t116404_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,10,0,5,3] [9] [] t116404 = true := by
  decide +kernel
def t116403 : CertTree := (.dual 9 [(1,p 0x2a990730739439c82c418820c2),(1,p 0x153c739820c6)] [])
theorem t116403_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,0,0,5,3] [9] [] t116403 = true := by
  decide +kernel
def t116402 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t116402_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,0,0,5,3] [9] [] t116402 = true := by
  decide +kernel
def t116401 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116401_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,0,0,5,3] [10,9] [] t116401 = true := by
  decide +kernel
def t116400 : CertTree := (.conflictDup 5 7 7 10)
theorem t116400_ok : checkTreeNode 11 72 11 [1,7,0,2,0,4,10,5,6,3] [] [] t116400 = true := by
  decide +kernel
def t116399 : CertTree := (.conflictDup 4 6 7 10)
theorem t116399_ok : checkTreeNode 11 72 11 [1,7,0,2,10,4,0,5,6,3] [] [] t116399 = true := by
  decide +kernel
def t116398 : CertTree := (.advance 7 9 t154076)
theorem t116398_ok : checkTreeNode 11 72 11 [1,7,10,2,0,4,0,5,6,3] [] [] t116398 = true := by
  dsimp only [t116398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154076_ok]
  decide +kernel
def t116397 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t116397_ok : checkTreeNode 11 72 11 [1,7,0,2,0,4,0,5,6,3] [10] [] t116397 = true := by
  decide +kernel
def t77964 : CertTree := (.advance 8 10 t116447)
theorem t77964_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,4,8,7,3] [] [] t77964 = true := by
  dsimp only [t77964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116447_ok]
  decide +kernel
def t77963 : CertTree := (.advance 8 10 t116446)
theorem t77963_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,4,8,7,3] [] [] t77963 = true := by
  dsimp only [t77963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116446_ok]
  decide +kernel
def t77962 : CertTree := (.conflictDup 0 3 7 9)
theorem t77962_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,4,8,7,3] [] [] t77962 = true := by
  decide +kernel
def t77961 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77961_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,4,8,7,3] [9] [] t77961 = true := by
  decide +kernel
def t77960 : CertTree := (.advance 8 10 t116445)
theorem t77960_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,4,9,7,3] [] [] t77960 = true := by
  dsimp only [t77960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116445_ok]
  decide +kernel
def t77959 : CertTree := (.advance 8 10 t116444)
theorem t77959_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,4,0,7,3] [] [] t77959 = true := by
  dsimp only [t77959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116444_ok]
  decide +kernel
def t77958 : CertTree := (.advance 8 10 t116443)
theorem t77958_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,4,0,7,3] [] [] t77958 = true := by
  dsimp only [t77958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116443_ok]
  decide +kernel
def t77957 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t77957_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,4,0,7,3] [9] [] t77957 = true := by
  decide +kernel
def t77956 : CertTree := (.conflictDup 5 7 8 10)
theorem t77956_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,4,7,9,3] [] [] t77956 = true := by
  decide +kernel
def t77955 : CertTree := (.conflictDup 3 5 6 8)
theorem t77955_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,4,7,0,3] [] [] t77955 = true := by
  decide +kernel
def t77954 : CertTree := (.conflictDup 2 4 6 8)
theorem t77954_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,4,7,0,3] [] [] t77954 = true := by
  decide +kernel
def t77953 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77953_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,4,7,0,3] [9] [] t77953 = true := by
  decide +kernel
def t77952 : CertTree := (.advance 3 5 t116442)
theorem t77952_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,4,7,9,3] [] [] t77952 = true := by
  dsimp only [t77952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116442_ok]
  decide +kernel
def t77951 : CertTree := (.advance 3 5 t116441)
theorem t77951_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,4,7,0,3] [] [] t77951 = true := by
  dsimp only [t77951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116441_ok]
  decide +kernel
def t77950 : CertTree := (.conflictDup 2 4 6 8)
theorem t77950_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,4,7,0,3] [] [] t77950 = true := by
  decide +kernel
def t77949 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t77949_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,4,7,0,3] [9] [] t77949 = true := by
  decide +kernel
def t77948 : CertTree := (.conflictDup 6 8 8 10)
theorem t77948_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,4,8,9,3] [] [] t77948 = true := by
  decide +kernel
def t77947 : CertTree := (.conflictDup 3 5 5 7)
theorem t77947_ok : checkTreeNode 11 72 10 [1,5,0,2,9,7,4,8,0,3] [] [] t77947 = true := by
  decide +kernel
def t77946 : CertTree := (.conflictDup 2 4 5 7)
theorem t77946_ok : checkTreeNode 11 72 10 [1,5,9,2,0,7,4,8,0,3] [] [] t77946 = true := by
  decide +kernel
def t77945 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77945_ok : checkTreeNode 11 72 10 [1,5,0,2,0,7,4,8,0,3] [9] [] t77945 = true := by
  decide +kernel
def t77944 : CertTree := (.advance 3 5 t116440)
theorem t77944_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,4,0,9,3] [] [] t77944 = true := by
  dsimp only [t77944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116440_ok]
  decide +kernel
def t77943 : CertTree := (.advance 3 5 t116439)
theorem t77943_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,4,9,0,3] [] [] t77943 = true := by
  dsimp only [t77943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116439_ok]
  decide +kernel
def t77942 : CertTree := (.conflictDup 2 4 5 7)
theorem t77942_ok : checkTreeNode 11 72 10 [1,5,9,2,8,7,4,0,0,3] [] [] t77942 = true := by
  decide +kernel
def t77941 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t77941_ok : checkTreeNode 11 72 10 [1,5,0,2,8,7,4,0,0,3] [9] [] t77941 = true := by
  decide +kernel
def t77940 : CertTree := (.branch false t116435 [(2,t116436),(5,t116437),(7,t116438)])
theorem t77940_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,4,0,8,3] [] [] t77940 = true := by
  dsimp only [t77940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116435_ok,t116436_ok,t116437_ok,t116438_ok]
  decide +kernel
def t77939 : CertTree := (.branch false t116431 [(2,t116432),(5,t116433),(8,t116434)])
theorem t77939_ok : checkTreeNode 11 72 10 [1,5,0,2,7,0,4,8,0,3] [] [] t77939 = true := by
  dsimp only [t77939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116431_ok,t116432_ok,t116433_ok,t116434_ok]
  decide +kernel
def t77938 : CertTree := (.branch false t116427 [(2,t116428),(7,t116429),(8,t116430)])
theorem t77938_ok : checkTreeNode 11 72 10 [1,5,0,2,7,8,4,0,0,3] [] [] t77938 = true := by
  dsimp only [t77938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116427_ok,t116428_ok,t116429_ok,t116430_ok]
  decide +kernel
def t77937 : CertTree := (.branch false t116423 [(1,t116424),(4,t116425),(6,t116426)])
theorem t77937_ok : checkTreeNode 11 72 10 [1,0,7,2,0,4,0,6,5,3] [] [] t77937 = true := by
  dsimp only [t77937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116423_ok,t116424_ok,t116425_ok,t116426_ok]
  decide +kernel
def t77936 : CertTree := (.advance 5 7 t116422)
theorem t77936_ok : checkTreeNode 11 72 10 [1,0,7,2,0,4,6,0,5,3] [] [] t77936 = true := by
  dsimp only [t77936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116422_ok]
  decide +kernel
def t77935 : CertTree := (.branch false t116418 [(2,t116419),(4,t116420),(6,t116421)])
theorem t77935_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,9,5,3] [] [] t77935 = true := by
  dsimp only [t77935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116418_ok,t116419_ok,t116420_ok,t116421_ok]
  decide +kernel
def t77934 : CertTree := (.branch false t116414 [(2,t116415),(4,t116416),(7,t116417)])
theorem t77934_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,9,0,5,3] [] [] t77934 = true := by
  dsimp only [t77934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116414_ok,t116415_ok,t116416_ok,t116417_ok]
  decide +kernel
def t77933 : CertTree := (.branch false t116410 [(2,t116411),(6,t116412),(7,t116413)])
theorem t77933_ok : checkTreeNode 11 72 10 [1,6,0,2,9,4,0,0,5,3] [] [] t77933 = true := by
  dsimp only [t77933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116410_ok,t116411_ok,t116412_ok,t116413_ok]
  decide +kernel
def t77932 : CertTree := (.branch false t116406 [(4,t116407),(6,t116408),(7,t116409)])
theorem t77932_ok : checkTreeNode 11 72 10 [1,6,9,2,0,4,0,0,5,3] [] [] t77932 = true := by
  dsimp only [t77932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116406_ok,t116407_ok,t116408_ok,t116409_ok]
  decide +kernel
def t77931 : CertTree := (.branch false t116401 [(2,t116402),(4,t116403),(6,t116404),(7,t116405)])
theorem t77931_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,0,5,3] [9] [] t77931 = true := by
  dsimp only [t77931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116401_ok,t116402_ok,t116403_ok,t116404_ok,t116405_ok]
  decide +kernel
def t77930 : CertTree := (.branch false t116397 [(2,t116398),(4,t116399),(6,t116400)])
theorem t77930_ok : checkTreeNode 11 72 10 [1,7,0,2,0,4,0,5,6,3] [] [] t77930 = true := by
  dsimp only [t77930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116397_ok,t116398_ok,t116399_ok,t116400_ok]
  decide +kernel
def t77929 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t77929_ok : checkTreeNode 11 72 10 [1,7,0,2,0,4,6,5,9,3] [] [] t77929 = true := by
  decide +kernel
def t77928 : CertTree := (.conflictDup 3 5 6 8)
theorem t77928_ok : checkTreeNode 11 72 10 [1,7,0,2,9,4,6,5,0,3] [] [] t77928 = true := by
  decide +kernel
def t77927 : CertTree := (.conflictDup 2 4 6 8)
theorem t77927_ok : checkTreeNode 11 72 10 [1,7,9,2,0,4,6,5,0,3] [] [] t77927 = true := by
  decide +kernel
def t77926 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77926_ok : checkTreeNode 11 72 10 [1,7,0,2,0,4,6,5,0,3] [9] [] t77926 = true := by
  decide +kernel
def t77925 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t77925_ok : checkTreeNode 11 72 10 [1,0,6,2,0,4,9,5,7,3] [] [] t77925 = true := by
  decide +kernel
def t77924 : CertTree := (.conflictDup 3 6 7 10)
theorem t77924_ok : checkTreeNode 11 72 10 [1,0,6,2,9,4,0,5,7,3] [] [] t77924 = true := by
  decide +kernel
def t77923 : CertTree := (.conflictDup 0 2 8 10)
theorem t77923_ok : checkTreeNode 11 72 10 [1,9,6,2,0,4,0,5,7,3] [] [] t77923 = true := by
  decide +kernel
def t77922 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77922_ok : checkTreeNode 11 72 10 [1,0,6,2,0,4,0,5,7,3] [9] [] t77922 = true := by
  decide +kernel
def t77921 : CertTree := (.conflictDup 6 8 8 10)
theorem t77921_ok : checkTreeNode 11 72 10 [1,0,6,2,0,4,7,5,9,3] [] [] t77921 = true := by
  decide +kernel
def t77920 : CertTree := (.conflictDup 3 5 5 7)
theorem t77920_ok : checkTreeNode 11 72 10 [1,0,6,2,9,4,7,5,0,3] [] [] t77920 = true := by
  decide +kernel
def t77919 : CertTree := (.conflictDup 0 3 5 8)
theorem t77919_ok : checkTreeNode 11 72 10 [1,9,6,2,0,4,7,5,0,3] [] [] t77919 = true := by
  decide +kernel
def t77918 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77918_ok : checkTreeNode 11 72 10 [1,0,6,2,0,4,7,5,0,3] [9] [] t77918 = true := by
  decide +kernel
def t77917 : CertTree := (.conflictDup 5 7 7 9)
theorem t77917_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,9,5,8,3] [] [] t77917 = true := by
  decide +kernel
def t77916 : CertTree := (.conflictDup 3 5 8 10)
theorem t77916_ok : checkTreeNode 11 72 10 [1,6,0,2,9,4,0,5,8,3] [] [] t77916 = true := by
  decide +kernel
def t77915 : CertTree := (.conflictDup 2 4 8 10)
theorem t77915_ok : checkTreeNode 11 72 10 [1,6,9,2,0,4,0,5,8,3] [] [] t77915 = true := by
  decide +kernel
def t77914 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t77914_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,0,5,8,3] [9] [] t77914 = true := by
  decide +kernel
def t77913 : CertTree := (.conflictDup 5 7 8 10)
theorem t77913_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,8,5,9,3] [] [] t77913 = true := by
  decide +kernel
def t77912 : CertTree := (.conflictDup 4 6 6 8)
theorem t77912_ok : checkTreeNode 11 72 10 [1,6,0,2,9,4,8,5,0,3] [] [] t77912 = true := by
  decide +kernel
def t77911 : CertTree := (.conflictDup 1 4 5 8)
theorem t77911_ok : checkTreeNode 11 72 10 [1,6,9,2,0,4,8,5,0,3] [] [] t77911 = true := by
  decide +kernel
def t77910 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77910_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,8,5,0,3] [9] [] t77910 = true := by
  decide +kernel
def t77909 : CertTree := (.conflictDup 4 6 8 10)
theorem t77909_ok : checkTreeNode 11 72 10 [1,6,0,2,8,4,0,5,9,3] [] [] t77909 = true := by
  decide +kernel
def t77908 : CertTree := (.conflictDup 3 6 6 8)
theorem t77908_ok : checkTreeNode 11 72 10 [1,6,0,2,8,4,9,5,0,3] [] [] t77908 = true := by
  decide +kernel
def t77907 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t77907_ok : checkTreeNode 11 72 10 [1,6,9,2,8,4,0,5,0,3] [] [] t77907 = true := by
  decide +kernel
def t77906 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t77906_ok : checkTreeNode 11 72 10 [1,6,0,2,8,4,0,5,0,3] [9] [] t77906 = true := by
  decide +kernel
def t44659 : CertTree := (.branch false t77961 [(2,t77962),(4,t77963),(5,t77964)])
theorem t44659_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,8,7,3] [] [] t44659 = true := by
  dsimp only [t44659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77961_ok,t77962_ok,t77963_ok,t77964_ok]
  decide +kernel
def t44658 : CertTree := (.branch false t77957 [(2,t77958),(4,t77959),(7,t77960)])
theorem t44658_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,4,0,7,3] [] [] t44658 = true := by
  dsimp only [t44658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77957_ok,t77958_ok,t77959_ok,t77960_ok]
  decide +kernel
def t44657 : CertTree := (.conflictDup 3 5 8 10)
theorem t44657_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,4,0,7,3] [] [] t44657 = true := by
  decide +kernel
def t44656 : CertTree := (.conflictDup 2 4 8 10)
theorem t44656_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,4,0,7,3] [] [] t44656 = true := by
  decide +kernel
def t44655 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t44655_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,0,7,3] [8] [] t44655 = true := by
  decide +kernel
def t44654 : CertTree := (.conflictDup 6 8 8 10)
theorem t44654_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,7,8,3] [] [] t44654 = true := by
  decide +kernel
def t44653 : CertTree := (.branch false t77953 [(2,t77954),(4,t77955),(8,t77956)])
theorem t44653_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,4,7,0,3] [] [] t44653 = true := by
  dsimp only [t44653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77953_ok,t77954_ok,t77955_ok,t77956_ok]
  decide +kernel
def t44652 : CertTree := (.branch false t77949 [(2,t77950),(5,t77951),(8,t77952)])
theorem t44652_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,4,7,0,3] [] [] t44652 = true := by
  dsimp only [t44652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77949_ok,t77950_ok,t77951_ok,t77952_ok]
  decide +kernel
def t44651 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t44651_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,4,7,0,3] [] [] t44651 = true := by
  decide +kernel
def t44650 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44650_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,4,7,0,3] [8] [] t44650 = true := by
  decide +kernel
def t44649 : CertTree := (.conflictDup 5 7 8 10)
theorem t44649_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,4,0,8,3] [] [] t44649 = true := by
  decide +kernel
def t44648 : CertTree := (.branch false t77945 [(2,t77946),(4,t77947),(8,t77948)])
theorem t44648_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,4,8,0,3] [] [] t44648 = true := by
  dsimp only [t44648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77945_ok,t77946_ok,t77947_ok,t77948_ok]
  decide +kernel
def t44647 : CertTree := (.branch false t77941 [(2,t77942),(7,t77943),(8,t77944)])
theorem t44647_ok : checkTreeNode 11 72 9 [1,5,0,2,8,7,4,0,0,3] [] [] t44647 = true := by
  dsimp only [t44647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77941_ok,t77942_ok,t77943_ok,t77944_ok]
  decide +kernel
def t44646 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t44646_ok : checkTreeNode 11 72 9 [1,5,8,2,0,7,4,0,0,3] [] [] t44646 = true := by
  decide +kernel
def t44645 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t44645_ok : checkTreeNode 11 72 9 [1,5,0,2,0,7,4,0,0,3] [8] [] t44645 = true := by
  decide +kernel
def t44644 : CertTree := (.advance 3 5 t77940)
theorem t44644_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,4,0,8,3] [] [] t44644 = true := by
  dsimp only [t44644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77940_ok]
  decide +kernel
def t44643 : CertTree := (.advance 3 5 t77939)
theorem t44643_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,4,8,0,3] [] [] t44643 = true := by
  dsimp only [t44643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77939_ok]
  decide +kernel
def t44642 : CertTree := (.advance 3 5 t77938)
theorem t44642_ok : checkTreeNode 11 72 9 [1,5,0,2,7,8,4,0,0,3] [] [] t44642 = true := by
  dsimp only [t44642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77938_ok]
  decide +kernel
def t44641 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t44641_ok : checkTreeNode 11 72 9 [1,5,8,2,7,0,4,0,0,3] [] [] t44641 = true := by
  decide +kernel
def t44640 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t44640_ok : checkTreeNode 11 72 9 [1,5,0,2,7,0,4,0,0,3] [8] [] t44640 = true := by
  decide +kernel
def t44639 : CertTree := (.advance 2 4 t77937)
theorem t44639_ok : checkTreeNode 11 72 9 [1,0,7,2,0,4,0,6,5,3] [] [] t44639 = true := by
  dsimp only [t44639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77937_ok]
  decide +kernel
def t44638 : CertTree := (.advance 2 4 t77936)
theorem t44638_ok : checkTreeNode 11 72 9 [1,0,7,2,0,4,6,0,5,3] [] [] t44638 = true := by
  dsimp only [t44638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77936_ok]
  decide +kernel
def t44637 : CertTree := (.branch false t77931 [(2,t77932),(4,t77933),(6,t77934),(7,t77935)])
theorem t44637_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,0,0,5,3] [] [] t44637 = true := by
  dsimp only [t44637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77931_ok,t77932_ok,t77933_ok,t77934_ok,t77935_ok]
  decide +kernel
def t44636 : CertTree := (.advance 8 10 t77930)
theorem t44636_ok : checkTreeNode 11 72 9 [1,7,0,2,0,4,0,5,6,3] [] [] t44636 = true := by
  dsimp only [t44636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77930_ok]
  decide +kernel
def t44635 : CertTree := (.conflictDup 6 8 8 10)
theorem t44635_ok : checkTreeNode 11 72 9 [1,0,7,2,0,4,6,5,8,3] [] [] t44635 = true := by
  decide +kernel
def t44634 : CertTree := (.conflictDup 3 5 5 7)
theorem t44634_ok : checkTreeNode 11 72 9 [1,0,7,2,8,4,6,5,0,3] [] [] t44634 = true := by
  decide +kernel
def t44633 : CertTree := (.conflictDup 1 3 5 8)
theorem t44633_ok : checkTreeNode 11 72 9 [1,8,7,2,0,4,6,5,0,3] [] [] t44633 = true := by
  decide +kernel
def t44632 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t44632_ok : checkTreeNode 11 72 9 [1,0,7,2,0,4,6,5,0,3] [8] [] t44632 = true := by
  decide +kernel
def t44631 : CertTree := (.branch false t77926 [(2,t77927),(4,t77928),(8,t77929)])
theorem t44631_ok : checkTreeNode 11 72 9 [1,7,0,2,0,4,6,5,0,3] [] [] t44631 = true := by
  dsimp only [t44631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77926_ok,t77927_ok,t77928_ok,t77929_ok]
  decide +kernel
def t44630 : CertTree := (.branch false t77922 [(1,t77923),(4,t77924),(6,t77925)])
theorem t44630_ok : checkTreeNode 11 72 9 [1,0,6,2,0,4,0,5,7,3] [] [] t44630 = true := by
  dsimp only [t44630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77922_ok,t77923_ok,t77924_ok,t77925_ok]
  decide +kernel
def t44629 : CertTree := (.branch false t77918 [(1,t77919),(4,t77920),(8,t77921)])
theorem t44629_ok : checkTreeNode 11 72 9 [1,0,6,2,0,4,7,5,0,3] [] [] t44629 = true := by
  dsimp only [t44629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77918_ok,t77919_ok,t77920_ok,t77921_ok]
  decide +kernel
def t44628 : CertTree := (.branch false t77914 [(2,t77915),(4,t77916),(6,t77917)])
theorem t44628_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,0,5,8,3] [] [] t44628 = true := by
  dsimp only [t44628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77914_ok,t77915_ok,t77916_ok,t77917_ok]
  decide +kernel
def t44627 : CertTree := (.branch false t77910 [(2,t77911),(4,t77912),(8,t77913)])
theorem t44627_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,8,5,0,3] [] [] t44627 = true := by
  dsimp only [t44627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77910_ok,t77911_ok,t77912_ok,t77913_ok]
  decide +kernel
def t44626 : CertTree := (.branch false t77906 [(2,t77907),(6,t77908),(8,t77909)])
theorem t44626_ok : checkTreeNode 11 72 9 [1,6,0,2,8,4,0,5,0,3] [] [] t44626 = true := by
  dsimp only [t44626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77906_ok,t77907_ok,t77908_ok,t77909_ok]
  decide +kernel
def t44625 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44625_ok : checkTreeNode 11 72 9 [1,6,8,2,0,4,0,5,0,3] [] [] t44625 = true := by
  decide +kernel
def t44624 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44624_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,0,5,0,3] [8] [] t44624 = true := by
  decide +kernel
def t21897 : CertTree := (.branch false t44655 [(2,t44656),(4,t44657),(5,t44658),(7,t44659)])
theorem t21897_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,4,0,7,3] [] [] t21897 = true := by
  dsimp only [t21897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44655_ok,t44656_ok,t44657_ok,t44658_ok,t44659_ok]
  decide +kernel
def t21896 : CertTree := (.branch false t44650 [(2,t44651),(4,t44652),(5,t44653),(8,t44654)])
theorem t21896_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,4,7,0,3] [] [] t21896 = true := by
  dsimp only [t21896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44650_ok,t44651_ok,t44652_ok,t44653_ok,t44654_ok]
  decide +kernel
def t21895 : CertTree := (.branch false t44645 [(2,t44646),(4,t44647),(7,t44648),(8,t44649)])
theorem t21895_ok : checkTreeNode 11 72 8 [1,5,0,2,0,7,4,0,0,3] [] [] t21895 = true := by
  dsimp only [t21895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44645_ok,t44646_ok,t44647_ok,t44648_ok,t44649_ok]
  decide +kernel
def t21894 : CertTree := (.branch false t44640 [(2,t44641),(5,t44642),(7,t44643),(8,t44644)])
theorem t21894_ok : checkTreeNode 11 72 8 [1,5,0,2,7,0,4,0,0,3] [] [] t21894 = true := by
  dsimp only [t21894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44640_ok,t44641_ok,t44642_ok,t44643_ok,t44644_ok]
  decide +kernel
def t21893 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21893_ok : checkTreeNode 11 72 8 [1,5,7,2,0,0,4,0,0,3] [] [] t21893 = true := by
  decide +kernel
def t21892 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t21892_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,4,0,0,3] [7] [] t21892 = true := by
  decide +kernel
def t21891 : CertTree := (.conflictDup 5 7 7 9)
theorem t21891_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,7,6,5,3] [] [] t21891 = true := by
  decide +kernel
def t21890 : CertTree := (.conflictDup 4 6 7 9)
theorem t21890_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,0,6,5,3] [] [] t21890 = true := by
  decide +kernel
def t21889 : CertTree := (.advance 8 10 t44639)
theorem t21889_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,0,6,5,3] [] [] t21889 = true := by
  dsimp only [t21889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44639_ok]
  decide +kernel
def t21888 : CertTree := (.conflictDup 0 2 8 10)
theorem t21888_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,0,6,5,3] [] [] t21888 = true := by
  decide +kernel
def t21887 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t21887_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,0,6,5,3] [7] [] t21887 = true := by
  decide +kernel
def t21886 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21886_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,6,7,5,3] [] [] t21886 = true := by
  decide +kernel
def t21885 : CertTree := (.dual 10004 [(417,p 0x2a520e290614828a41079a3082),(833,p 0x942048a1082),(833,p 0x842048a1082),(1250,p 0x842038a1082)] [])
theorem t21885_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,6,0,5,3] [] [] t21885 = true := by
  decide +kernel
def t21884 : CertTree := (.advance 8 10 t44638)
theorem t21884_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,6,0,5,3] [] [] t21884 = true := by
  dsimp only [t21884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44638_ok]
  decide +kernel
def t21883 : CertTree := (.conflictDup 0 2 8 10)
theorem t21883_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,6,0,5,3] [] [] t21883 = true := by
  decide +kernel
def t21882 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t21882_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,6,0,5,3] [7] [] t21882 = true := by
  decide +kernel
def t21881 : CertTree := (.advance 8 10 t44637)
theorem t21881_ok : checkTreeNode 11 72 8 [1,6,0,2,0,4,0,0,5,3] [] [] t21881 = true := by
  dsimp only [t21881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44637_ok]
  decide +kernel
def t21880 : CertTree := (.conflictDup 5 7 7 9)
theorem t21880_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,7,5,6,3] [] [] t21880 = true := by
  decide +kernel
def t21879 : CertTree := (.conflictDup 3 5 8 10)
theorem t21879_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,0,5,6,3] [] [] t21879 = true := by
  decide +kernel
def t21878 : CertTree := (.conflictDup 2 4 8 10)
theorem t21878_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,0,5,6,3] [] [] t21878 = true := by
  decide +kernel
def t21877 : CertTree := (.advance 0 2 t44636)
theorem t21877_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,0,5,6,3] [] [] t21877 = true := by
  dsimp only [t21877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44636_ok]
  decide +kernel
def t21876 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t21876_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,0,5,6,3] [7] [] t21876 = true := by
  decide +kernel
def t21875 : CertTree := (.conflictDup 5 7 8 10)
theorem t21875_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,6,5,7,3] [] [] t21875 = true := by
  decide +kernel
def t21874 : CertTree := (.conflictDup 4 6 6 8)
theorem t21874_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,6,5,0,3] [] [] t21874 = true := by
  decide +kernel
def t21873 : CertTree := (.branch false t44632 [(1,t44633),(4,t44634),(8,t44635)])
theorem t21873_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,6,5,0,3] [] [] t21873 = true := by
  dsimp only [t21873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44632_ok,t44633_ok,t44634_ok,t44635_ok]
  decide +kernel
def t21872 : CertTree := (.advance 0 2 t44631)
theorem t21872_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,6,5,0,3] [] [] t21872 = true := by
  dsimp only [t21872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44631_ok]
  decide +kernel
def t21871 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21871_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,6,5,0,3] [7] [] t21871 = true := by
  decide +kernel
def t21870 : CertTree := (.conflictDup 4 6 8 10)
theorem t21870_ok : checkTreeNode 11 72 8 [1,0,0,2,6,4,0,5,7,3] [] [] t21870 = true := by
  decide +kernel
def t21869 : CertTree := (.conflictDup 3 6 6 8)
theorem t21869_ok : checkTreeNode 11 72 8 [1,0,0,2,6,4,7,5,0,3] [] [] t21869 = true := by
  decide +kernel
def t21868 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21868_ok : checkTreeNode 11 72 8 [1,0,7,2,6,4,0,5,0,3] [] [] t21868 = true := by
  decide +kernel
def t21867 : CertTree := (.conflictDup 0 2 3 5)
theorem t21867_ok : checkTreeNode 11 72 8 [1,7,0,2,6,4,0,5,0,3] [] [] t21867 = true := by
  decide +kernel
def t21866 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t21866_ok : checkTreeNode 11 72 8 [1,0,0,2,6,4,0,5,0,3] [7] [] t21866 = true := by
  decide +kernel
def t21865 : CertTree := (.advance 2 4 t44630)
theorem t21865_ok : checkTreeNode 11 72 8 [1,0,6,2,0,4,0,5,7,3] [] [] t21865 = true := by
  dsimp only [t21865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44630_ok]
  decide +kernel
def t21864 : CertTree := (.advance 2 4 t44629)
theorem t21864_ok : checkTreeNode 11 72 8 [1,0,6,2,0,4,7,5,0,3] [] [] t21864 = true := by
  dsimp only [t21864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44629_ok]
  decide +kernel
def t21863 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21863_ok : checkTreeNode 11 72 8 [1,0,6,2,7,4,0,5,0,3] [] [] t21863 = true := by
  decide +kernel
def t21862 : CertTree := (.conflictDup 0 2 2 4)
theorem t21862_ok : checkTreeNode 11 72 8 [1,7,6,2,0,4,0,5,0,3] [] [] t21862 = true := by
  decide +kernel
def t21861 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21861_ok : checkTreeNode 11 72 8 [1,0,6,2,0,4,0,5,0,3] [7] [] t21861 = true := by
  decide +kernel
def t21860 : CertTree := (.branch false t44624 [(2,t44625),(4,t44626),(6,t44627),(8,t44628)])
theorem t21860_ok : checkTreeNode 11 72 8 [1,6,0,2,0,4,0,5,0,3] [] [] t21860 = true := by
  dsimp only [t21860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44624_ok,t44625_ok,t44626_ok,t44627_ok,t44628_ok]
  decide +kernel
def t8277 : CertTree := (.branch false t21892 [(2,t21893),(4,t21894),(5,t21895),(7,t21896),(8,t21897)])
theorem t8277_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,4,0,0,3] [] [] t8277 = true := by
  dsimp only [t8277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21892_ok,t21893_ok,t21894_ok,t21895_ok,t21896_ok,t21897_ok]
  decide +kernel
def t8276 : CertTree := (.branch false t21887 [(1,t21888),(2,t21889),(4,t21890),(6,t21891)])
theorem t8276_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,6,5,3] [] [] t8276 = true := by
  dsimp only [t8276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21887_ok,t21888_ok,t21889_ok,t21890_ok,t21891_ok]
  decide +kernel
def t8275 : CertTree := (.branch false t21882 [(1,t21883),(2,t21884),(4,t21885),(7,t21886)])
theorem t8275_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,6,0,5,3] [] [] t8275 = true := by
  dsimp only [t8275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21882_ok,t21883_ok,t21884_ok,t21885_ok,t21886_ok]
  decide +kernel
def t8274 : CertTree := (.conflictDup 3 5 8 10)
theorem t8274_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,0,0,5,3] [] [] t8274 = true := by
  decide +kernel
def t8273 : CertTree := (.conflictDup 2 4 8 10)
theorem t8273_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,0,0,5,3] [] [] t8273 = true := by
  decide +kernel
def t8272 : CertTree := (.advance 0 2 t21881)
theorem t8272_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,0,0,5,3] [] [] t8272 = true := by
  dsimp only [t8272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21881_ok]
  decide +kernel
def t8271 : CertTree := (.dual 10001 [(159,p 0xaaa49cc3c72906962882),(1111,p 0xaaa41cc3c62905922082),(317,p 0x2a39ce34629048a1082),(476,p 0x39ce14a50a1082)] [])
theorem t8271_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,0,5,3] [6] [] t8271 = true := by
  decide +kernel
def t8270 : CertTree := (.branch false t21876 [(1,t21877),(2,t21878),(4,t21879),(6,t21880)])
theorem t8270_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,5,6,3] [] [] t8270 = true := by
  dsimp only [t8270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21876_ok,t21877_ok,t21878_ok,t21879_ok,t21880_ok]
  decide +kernel
def t8269 : CertTree := (.branch false t21871 [(1,t21872),(2,t21873),(4,t21874),(8,t21875)])
theorem t8269_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,6,5,0,3] [] [] t8269 = true := by
  dsimp only [t8269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21871_ok,t21872_ok,t21873_ok,t21874_ok,t21875_ok]
  decide +kernel
def t8268 : CertTree := (.branch false t21866 [(1,t21867),(2,t21868),(6,t21869),(8,t21870)])
theorem t8268_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,0,5,0,3] [] [] t8268 = true := by
  dsimp only [t8268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21866_ok,t21867_ok,t21868_ok,t21869_ok,t21870_ok]
  decide +kernel
def t8267 : CertTree := (.branch false t21861 [(1,t21862),(4,t21863),(6,t21864),(8,t21865)])
theorem t8267_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,0,5,0,3] [] [] t8267 = true := by
  dsimp only [t8267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21861_ok,t21862_ok,t21863_ok,t21864_ok,t21865_ok]
  decide +kernel
def t8266 : CertTree := (.advance 0 2 t21860)
theorem t8266_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,0,5,0,3] [] [] t8266 = true := by
  dsimp only [t8266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21860_ok]
  decide +kernel
def t8265 : CertTree := (.dual 50 [(2,p 0x1529282a51cc4472906962882),(4,p 0x1529282a41cc3c62905922082),(1,p 0x2a525034629048a1082)] [])
theorem t8265_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,0,5,0,3] [6] [] t8265 = true := by
  decide +kernel
def t2449 : CertTree := (.advance 0 2 t8277)
theorem t2449_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,4,0,0,3] [] [] t2449 = true := by
  dsimp only [t2449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8277_ok]
  decide +kernel
def t2448 : CertTree := (.dual 10002 [(1364,p 0x2aa9483913c62905922082),(454,p 0x2a42103c629438a1082),(455,p 0x14948d14a50a1082)] [])
theorem t2448_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,0,0,3] [5] [] t2448 = true := by
  decide +kernel
def t2447 : CertTree := (.branch false t8271 [(1,t8272),(2,t8273),(4,t8274),(6,t8275),(7,t8276)])
theorem t2447_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,0,5,3] [] [] t2447 = true := by
  dsimp only [t2447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8271_ok,t8272_ok,t8273_ok,t8274_ok,t8275_ok,t8276_ok]
  decide +kernel
def t2446 : CertTree := (.branch false t8265 [(1,t8266),(2,t8267),(4,t8268),(6,t8269),(8,t8270)])
theorem t2446_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,5,0,3] [] [] t2446 = true := by
  dsimp only [t2446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8265_ok,t8266_ok,t8267_ok,t8268_ok,t8269_ok,t8270_ok]
  decide +kernel
end Pure11L72
