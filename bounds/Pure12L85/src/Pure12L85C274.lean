import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204891 : CertTree := (.conflictDup 2 5 7 11)
theorem t204891_ok : checkTreeNode 12 85 15 [1,0,3,10,12,8,7,14,5,4,2] [] [] t204891 = true := by
  decide +kernel
def t204890 : CertTree := (.conflictDup 0 2 5 7)
theorem t204890_ok : checkTreeNode 12 85 15 [1,14,3,10,12,8,7,0,5,4,2] [] [] t204890 = true := by
  decide +kernel
def t204889 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t204889_ok : checkTreeNode 12 85 15 [1,0,3,10,12,8,7,0,5,4,2] [14] [] t204889 = true := by
  decide +kernel
def t204888 : CertTree := (.conflictDup 5 7 7 9)
theorem t204888_ok : checkTreeNode 12 85 15 [1,0,3,10,8,12,7,14,5,4,2] [] [] t204888 = true := by
  decide +kernel
def t204887 : CertTree := (.conflictDup 1 4 4 7)
theorem t204887_ok : checkTreeNode 12 85 15 [1,14,3,10,8,12,7,0,5,4,2] [] [] t204887 = true := by
  decide +kernel
def t204886 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t204886_ok : checkTreeNode 12 85 15 [1,0,3,10,8,12,7,0,5,4,2] [14] [] t204886 = true := by
  decide +kernel
def t204885 : CertTree := (.conflictDup 2 5 7 11)
theorem t204885_ok : checkTreeNode 12 85 15 [1,0,3,10,12,7,8,14,5,4,2] [] [] t204885 = true := by
  decide +kernel
def t204884 : CertTree := (.conflictDup 0 2 5 7)
theorem t204884_ok : checkTreeNode 12 85 15 [1,14,3,10,12,7,8,0,5,4,2] [] [] t204884 = true := by
  decide +kernel
def t204883 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t204883_ok : checkTreeNode 12 85 15 [1,0,3,10,12,7,8,0,5,4,2] [14] [] t204883 = true := by
  decide +kernel
def t193795 : CertTree := (.branch false t204889 [(1,t204890),(7,t204891)])
theorem t193795_ok : checkTreeNode 12 85 14 [1,0,3,10,12,8,7,0,5,4,2] [] [] t193795 = true := by
  dsimp only [t193795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204889_ok,t204890_ok,t204891_ok]
  decide +kernel
def t193794 : CertTree := (.conflictDup 4 6 7 9)
theorem t193794_ok : checkTreeNode 12 85 14 [1,0,3,12,8,10,7,13,5,4,2] [] [] t193794 = true := by
  decide +kernel
def t193793 : CertTree := (.conflictDup 0 3 5 7)
theorem t193793_ok : checkTreeNode 12 85 14 [1,13,3,12,8,10,7,0,5,4,2] [] [] t193793 = true := by
  decide +kernel
def t193792 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t193792_ok : checkTreeNode 12 85 14 [1,0,3,12,8,10,7,0,5,4,2] [13] [] t193792 = true := by
  decide +kernel
def t193791 : CertTree := (.branch false t204886 [(1,t204887),(7,t204888)])
theorem t193791_ok : checkTreeNode 12 85 14 [1,0,3,10,8,12,7,0,5,4,2] [] [] t193791 = true := by
  dsimp only [t193791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204886_ok,t204887_ok,t204888_ok]
  decide +kernel
def t193790 : CertTree := (.branch false t204883 [(1,t204884),(7,t204885)])
theorem t193790_ok : checkTreeNode 12 85 14 [1,0,3,10,12,7,8,0,5,4,2] [] [] t193790 = true := by
  dsimp only [t193790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204883_ok,t204884_ok,t204885_ok]
  decide +kernel
def t193789 : CertTree := (.conflictDup 2 5 7 10)
theorem t193789_ok : checkTreeNode 12 85 14 [1,0,3,12,7,10,8,13,5,4,2] [] [] t193789 = true := by
  decide +kernel
def t193788 : CertTree := (.conflictDup 0 3 4 6)
theorem t193788_ok : checkTreeNode 12 85 14 [1,13,3,12,7,10,8,0,5,4,2] [] [] t193788 = true := by
  decide +kernel
def t193787 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t193787_ok : checkTreeNode 12 85 14 [1,0,3,12,7,10,8,0,5,4,2] [13] [] t193787 = true := by
  decide +kernel
def t171728 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t171728_ok : checkTreeNode 12 85 13 [1,0,3,0,10,8,7,12,5,4,2] [] [] t171728 = true := by
  decide +kernel
def t171727 : CertTree := (.conflictDup 2 4 5 7)
theorem t171727_ok : checkTreeNode 12 85 13 [1,0,3,12,10,8,7,0,5,4,2] [] [] t171727 = true := by
  decide +kernel
def t171726 : CertTree := (.conflictDup 1 3 5 7)
theorem t171726_ok : checkTreeNode 12 85 13 [1,12,3,0,10,8,7,0,5,4,2] [] [] t171726 = true := by
  decide +kernel
def t171725 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171725_ok : checkTreeNode 12 85 13 [1,0,3,0,10,8,7,0,5,4,2] [12] [] t171725 = true := by
  decide +kernel
def t171724 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171724_ok : checkTreeNode 12 85 13 [1,0,3,10,0,8,7,12,5,4,2] [] [] t171724 = true := by
  decide +kernel
def t171723 : CertTree := (.advance 2 4 t193795)
theorem t171723_ok : checkTreeNode 12 85 13 [1,0,3,10,12,8,7,0,5,4,2] [] [] t171723 = true := by
  dsimp only [t171723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193795_ok]
  decide +kernel
def t171722 : CertTree := (.conflictDup 1 3 5 7)
theorem t171722_ok : checkTreeNode 12 85 13 [1,12,3,10,0,8,7,0,5,4,2] [] [] t171722 = true := by
  decide +kernel
def t171721 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171721_ok : checkTreeNode 12 85 13 [1,0,3,10,0,8,7,0,5,4,2] [12] [] t171721 = true := by
  decide +kernel
def t171720 : CertTree := (.conflictDup 5 7 7 9)
theorem t171720_ok : checkTreeNode 12 85 13 [1,0,3,0,8,10,7,12,5,4,2] [] [] t171720 = true := by
  decide +kernel
def t171719 : CertTree := (.branch false t193792 [(1,t193793),(7,t193794)])
theorem t171719_ok : checkTreeNode 12 85 13 [1,0,3,12,8,10,7,0,5,4,2] [] [] t171719 = true := by
  dsimp only [t171719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193792_ok,t193793_ok,t193794_ok]
  decide +kernel
def t171718 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t171718_ok : checkTreeNode 12 85 13 [1,12,3,0,8,10,7,0,5,4,2] [] [] t171718 = true := by
  decide +kernel
def t171717 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171717_ok : checkTreeNode 12 85 13 [1,0,3,0,8,10,7,0,5,4,2] [12] [] t171717 = true := by
  decide +kernel
def t171716 : CertTree := (.conflictDup 2 5 7 10)
theorem t171716_ok : checkTreeNode 12 85 13 [1,0,3,10,8,0,7,12,5,4,2] [] [] t171716 = true := by
  decide +kernel
def t171715 : CertTree := (.advance 2 4 t193791)
theorem t171715_ok : checkTreeNode 12 85 13 [1,0,3,10,8,12,7,0,5,4,2] [] [] t171715 = true := by
  dsimp only [t171715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193791_ok]
  decide +kernel
def t171714 : CertTree := (.conflictDup 0 2 2 4)
theorem t171714_ok : checkTreeNode 12 85 13 [1,12,3,10,8,0,7,0,5,4,2] [] [] t171714 = true := by
  decide +kernel
def t171713 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t171713_ok : checkTreeNode 12 85 13 [1,0,3,10,8,0,7,0,5,4,2] [12] [] t171713 = true := by
  decide +kernel
def t171712 : CertTree := (.conflictDup 4 6 7 9)
theorem t171712_ok : checkTreeNode 12 85 13 [1,0,3,0,10,7,8,12,5,4,2] [] [] t171712 = true := by
  decide +kernel
def t171711 : CertTree := (.conflictDup 2 4 5 7)
theorem t171711_ok : checkTreeNode 12 85 13 [1,0,3,12,10,7,8,0,5,4,2] [] [] t171711 = true := by
  decide +kernel
def t171710 : CertTree := (.conflictDup 1 3 5 7)
theorem t171710_ok : checkTreeNode 12 85 13 [1,12,3,0,10,7,8,0,5,4,2] [] [] t171710 = true := by
  decide +kernel
def t171709 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171709_ok : checkTreeNode 12 85 13 [1,0,3,0,10,7,8,0,5,4,2] [12] [] t171709 = true := by
  decide +kernel
def t171708 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171708_ok : checkTreeNode 12 85 13 [1,0,3,10,0,7,8,12,5,4,2] [] [] t171708 = true := by
  decide +kernel
def t171707 : CertTree := (.advance 2 4 t193790)
theorem t171707_ok : checkTreeNode 12 85 13 [1,0,3,10,12,7,8,0,5,4,2] [] [] t171707 = true := by
  dsimp only [t171707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193790_ok]
  decide +kernel
def t171706 : CertTree := (.conflictDup 1 3 5 7)
theorem t171706_ok : checkTreeNode 12 85 13 [1,12,3,10,0,7,8,0,5,4,2] [] [] t171706 = true := by
  decide +kernel
def t171705 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171705_ok : checkTreeNode 12 85 13 [1,0,3,10,0,7,8,0,5,4,2] [12] [] t171705 = true := by
  decide +kernel
def t171704 : CertTree := (.conflictDup 5 7 7 9)
theorem t171704_ok : checkTreeNode 12 85 13 [1,0,3,0,8,7,10,12,5,4,2] [] [] t171704 = true := by
  decide +kernel
def t171703 : CertTree := (.conflictDup 2 4 4 6)
theorem t171703_ok : checkTreeNode 12 85 13 [1,0,3,12,8,7,10,0,5,4,2] [] [] t171703 = true := by
  decide +kernel
def t171702 : CertTree := (.conflictDup 1 3 4 6)
theorem t171702_ok : checkTreeNode 12 85 13 [1,12,3,0,8,7,10,0,5,4,2] [] [] t171702 = true := by
  decide +kernel
def t171701 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171701_ok : checkTreeNode 12 85 13 [1,0,3,0,8,7,10,0,5,4,2] [12] [] t171701 = true := by
  decide +kernel
def t171700 : CertTree := (.conflictDup 4 6 7 9)
theorem t171700_ok : checkTreeNode 12 85 13 [1,0,3,0,7,10,8,12,5,4,2] [] [] t171700 = true := by
  decide +kernel
def t171699 : CertTree := (.branch false t193787 [(1,t193788),(7,t193789)])
theorem t171699_ok : checkTreeNode 12 85 13 [1,0,3,12,7,10,8,0,5,4,2] [] [] t171699 = true := by
  dsimp only [t171699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193787_ok,t193788_ok,t193789_ok]
  decide +kernel
def t171698 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t171698_ok : checkTreeNode 12 85 13 [1,12,3,0,7,10,8,0,5,4,2] [] [] t171698 = true := by
  decide +kernel
def t171697 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171697_ok : checkTreeNode 12 85 13 [1,0,3,0,7,10,8,0,5,4,2] [12] [] t171697 = true := by
  decide +kernel
def t171696 : CertTree := (.conflictDup 3 5 7 9)
theorem t171696_ok : checkTreeNode 12 85 13 [1,0,3,10,7,0,8,12,5,4,2] [] [] t171696 = true := by
  decide +kernel
def t171695 : CertTree := (.conflictDup 2 5 5 7)
theorem t171695_ok : checkTreeNode 12 85 13 [1,0,3,10,7,12,8,0,5,4,2] [] [] t171695 = true := by
  decide +kernel
def t171694 : CertTree := (.conflictDup 0 2 2 4)
theorem t171694_ok : checkTreeNode 12 85 13 [1,12,3,10,7,0,8,0,5,4,2] [] [] t171694 = true := by
  decide +kernel
def t171693 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t171693_ok : checkTreeNode 12 85 13 [1,0,3,10,7,0,8,0,5,4,2] [12] [] t171693 = true := by
  decide +kernel
def t171692 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t171692_ok : checkTreeNode 12 85 13 [1,0,3,0,7,8,10,12,5,4,2] [] [] t171692 = true := by
  decide +kernel
def t171691 : CertTree := (.conflictDup 2 4 4 6)
theorem t171691_ok : checkTreeNode 12 85 13 [1,0,3,12,7,8,10,0,5,4,2] [] [] t171691 = true := by
  decide +kernel
def t171690 : CertTree := (.conflictDup 1 3 4 6)
theorem t171690_ok : checkTreeNode 12 85 13 [1,12,3,0,7,8,10,0,5,4,2] [] [] t171690 = true := by
  decide +kernel
def t171689 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171689_ok : checkTreeNode 12 85 13 [1,0,3,0,7,8,10,0,5,4,2] [12] [] t171689 = true := by
  decide +kernel
def t136977 : CertTree := (.branch false t171725 [(1,t171726),(3,t171727),(7,t171728)])
theorem t136977_ok : checkTreeNode 12 85 12 [1,0,3,0,10,8,7,0,5,4,2] [] [] t136977 = true := by
  dsimp only [t136977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171725_ok,t171726_ok,t171727_ok,t171728_ok]
  decide +kernel
def t136976 : CertTree := (.branch false t171721 [(1,t171722),(4,t171723),(7,t171724)])
theorem t136976_ok : checkTreeNode 12 85 12 [1,0,3,10,0,8,7,0,5,4,2] [] [] t136976 = true := by
  dsimp only [t136976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171721_ok,t171722_ok,t171723_ok,t171724_ok]
  decide +kernel
def t136975 : CertTree := (.branch false t171717 [(1,t171718),(3,t171719),(7,t171720)])
theorem t136975_ok : checkTreeNode 12 85 12 [1,0,3,0,8,10,7,0,5,4,2] [] [] t136975 = true := by
  dsimp only [t136975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171717_ok,t171718_ok,t171719_ok,t171720_ok]
  decide +kernel
def t136974 : CertTree := (.branch false t171713 [(1,t171714),(5,t171715),(7,t171716)])
theorem t136974_ok : checkTreeNode 12 85 12 [1,0,3,10,8,0,7,0,5,4,2] [] [] t136974 = true := by
  dsimp only [t136974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171713_ok,t171714_ok,t171715_ok,t171716_ok]
  decide +kernel
def t136973 : CertTree := (.branch false t171709 [(1,t171710),(3,t171711),(7,t171712)])
theorem t136973_ok : checkTreeNode 12 85 12 [1,0,3,0,10,7,8,0,5,4,2] [] [] t136973 = true := by
  dsimp only [t136973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171709_ok,t171710_ok,t171711_ok,t171712_ok]
  decide +kernel
def t136972 : CertTree := (.branch false t171705 [(1,t171706),(4,t171707),(7,t171708)])
theorem t136972_ok : checkTreeNode 12 85 12 [1,0,3,10,0,7,8,0,5,4,2] [] [] t136972 = true := by
  dsimp only [t136972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171705_ok,t171706_ok,t171707_ok,t171708_ok]
  decide +kernel
def t136971 : CertTree := (.branch false t171701 [(1,t171702),(3,t171703),(7,t171704)])
theorem t136971_ok : checkTreeNode 12 85 12 [1,0,3,0,8,7,10,0,5,4,2] [] [] t136971 = true := by
  dsimp only [t136971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171701_ok,t171702_ok,t171703_ok,t171704_ok]
  decide +kernel
def t136970 : CertTree := (.branch false t171697 [(1,t171698),(3,t171699),(7,t171700)])
theorem t136970_ok : checkTreeNode 12 85 12 [1,0,3,0,7,10,8,0,5,4,2] [] [] t136970 = true := by
  dsimp only [t136970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171697_ok,t171698_ok,t171699_ok,t171700_ok]
  decide +kernel
def t136969 : CertTree := (.branch false t171693 [(1,t171694),(5,t171695),(7,t171696)])
theorem t136969_ok : checkTreeNode 12 85 12 [1,0,3,10,7,0,8,0,5,4,2] [] [] t136969 = true := by
  dsimp only [t136969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171693_ok,t171694_ok,t171695_ok,t171696_ok]
  decide +kernel
def t136968 : CertTree := (.branch false t171689 [(1,t171690),(3,t171691),(7,t171692)])
theorem t136968_ok : checkTreeNode 12 85 12 [1,0,3,0,7,8,10,0,5,4,2] [] [] t136968 = true := by
  dsimp only [t136968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171689_ok,t171690_ok,t171691_ok,t171692_ok]
  decide +kernel
def t98520 : CertTree := (.conflictDup 5 7 7 9)
theorem t98520_ok : checkTreeNode 12 85 11 [1,0,3,0,0,8,7,10,5,4,2] [] [] t98520 = true := by
  decide +kernel
def t98519 : CertTree := (.advance 8 11 t136977)
theorem t98519_ok : checkTreeNode 12 85 11 [1,0,3,0,10,8,7,0,5,4,2] [] [] t98519 = true := by
  dsimp only [t98519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136977_ok]
  decide +kernel
def t98518 : CertTree := (.advance 8 11 t136976)
theorem t98518_ok : checkTreeNode 12 85 11 [1,0,3,10,0,8,7,0,5,4,2] [] [] t98518 = true := by
  dsimp only [t98518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136976_ok]
  decide +kernel
def t98517 : CertTree := (.conflictDup 0 2 8 11)
theorem t98517_ok : checkTreeNode 12 85 11 [1,10,3,0,0,8,7,0,5,4,2] [] [] t98517 = true := by
  decide +kernel
def t98516 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t98516_ok : checkTreeNode 12 85 11 [1,0,3,0,0,8,7,0,5,4,2] [10] [] t98516 = true := by
  decide +kernel
def t98515 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t98515_ok : checkTreeNode 12 85 11 [1,0,3,0,8,0,7,10,5,4,2] [] [] t98515 = true := by
  decide +kernel
def t98514 : CertTree := (.advance 8 11 t136975)
theorem t98514_ok : checkTreeNode 12 85 11 [1,0,3,0,8,10,7,0,5,4,2] [] [] t98514 = true := by
  dsimp only [t98514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136975_ok]
  decide +kernel
def t98513 : CertTree := (.advance 8 11 t136974)
theorem t98513_ok : checkTreeNode 12 85 11 [1,0,3,10,8,0,7,0,5,4,2] [] [] t98513 = true := by
  dsimp only [t98513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136974_ok]
  decide +kernel
def t98512 : CertTree := (.conflictDup 0 2 8 11)
theorem t98512_ok : checkTreeNode 12 85 11 [1,10,3,0,8,0,7,0,5,4,2] [] [] t98512 = true := by
  decide +kernel
def t98511 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t98511_ok : checkTreeNode 12 85 11 [1,0,3,0,8,0,7,0,5,4,2] [10] [] t98511 = true := by
  decide +kernel
def t98510 : CertTree := (.conflictDup 5 7 7 9)
theorem t98510_ok : checkTreeNode 12 85 11 [1,0,3,0,0,7,8,10,5,4,2] [] [] t98510 = true := by
  decide +kernel
def t98509 : CertTree := (.advance 8 11 t136973)
theorem t98509_ok : checkTreeNode 12 85 11 [1,0,3,0,10,7,8,0,5,4,2] [] [] t98509 = true := by
  dsimp only [t98509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136973_ok]
  decide +kernel
def t98508 : CertTree := (.advance 8 11 t136972)
theorem t98508_ok : checkTreeNode 12 85 11 [1,0,3,10,0,7,8,0,5,4,2] [] [] t98508 = true := by
  dsimp only [t98508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136972_ok]
  decide +kernel
def t98507 : CertTree := (.conflictDup 0 2 8 11)
theorem t98507_ok : checkTreeNode 12 85 11 [1,10,3,0,0,7,8,0,5,4,2] [] [] t98507 = true := by
  decide +kernel
def t98506 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t98506_ok : checkTreeNode 12 85 11 [1,0,3,0,0,7,8,0,5,4,2] [10] [] t98506 = true := by
  decide +kernel
def t98505 : CertTree := (.conflictDup 4 6 7 9)
theorem t98505_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,0,10,5,4,2] [] [] t98505 = true := by
  decide +kernel
def t98504 : CertTree := (.advance 8 11 t136971)
theorem t98504_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,10,0,5,4,2] [] [] t98504 = true := by
  dsimp only [t98504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136971_ok]
  decide +kernel
def t98503 : CertTree := (.dual 10002 [(833,p 0xba641cc1ce5122082),(834,p 0xba239cc1ce5122082),(1666,p 0x39ce)] [])
theorem t98503_ok : checkTreeNode 12 85 11 [1,0,3,10,8,7,0,0,5,4,2] [] [] t98503 = true := by
  decide +kernel
def t98502 : CertTree := (.conflictDup 0 2 8 11)
theorem t98502_ok : checkTreeNode 12 85 11 [1,10,3,0,8,7,0,0,5,4,2] [] [] t98502 = true := by
  decide +kernel
def t98501 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t98501_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,0,0,5,4,2] [10] [] t98501 = true := by
  decide +kernel
def t98500 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t98500_ok : checkTreeNode 12 85 11 [1,0,3,0,7,0,8,10,5,4,2] [] [] t98500 = true := by
  decide +kernel
def t98499 : CertTree := (.advance 8 11 t136970)
theorem t98499_ok : checkTreeNode 12 85 11 [1,0,3,0,7,10,8,0,5,4,2] [] [] t98499 = true := by
  dsimp only [t98499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136970_ok]
  decide +kernel
def t98498 : CertTree := (.advance 8 11 t136969)
theorem t98498_ok : checkTreeNode 12 85 11 [1,0,3,10,7,0,8,0,5,4,2] [] [] t98498 = true := by
  dsimp only [t98498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136969_ok]
  decide +kernel
def t98497 : CertTree := (.conflictDup 0 2 8 11)
theorem t98497_ok : checkTreeNode 12 85 11 [1,10,3,0,7,0,8,0,5,4,2] [] [] t98497 = true := by
  decide +kernel
def t98496 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t98496_ok : checkTreeNode 12 85 11 [1,0,3,0,7,0,8,0,5,4,2] [10] [] t98496 = true := by
  decide +kernel
def t98495 : CertTree := (.conflictDup 4 6 7 9)
theorem t98495_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,0,10,5,4,2] [] [] t98495 = true := by
  decide +kernel
def t98494 : CertTree := (.advance 8 11 t136968)
theorem t98494_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,10,0,5,4,2] [] [] t98494 = true := by
  dsimp only [t98494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136968_ok]
  decide +kernel
def t98493 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t98493_ok : checkTreeNode 12 85 11 [1,0,3,10,7,8,0,0,5,4,2] [] [] t98493 = true := by
  decide +kernel
def t98492 : CertTree := (.conflictDup 0 2 8 11)
theorem t98492_ok : checkTreeNode 12 85 11 [1,10,3,0,7,8,0,0,5,4,2] [] [] t98492 = true := by
  decide +kernel
def t98491 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t98491_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,0,0,5,4,2] [10] [] t98491 = true := by
  decide +kernel
def t60671 : CertTree := (.branch false t98516 [(1,t98517),(3,t98518),(4,t98519),(7,t98520)])
theorem t60671_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,7,0,5,4,2] [] [] t60671 = true := by
  dsimp only [t60671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98516_ok,t98517_ok,t98518_ok,t98519_ok,t98520_ok]
  decide +kernel
def t60670 : CertTree := (.branch false t98511 [(1,t98512),(3,t98513),(5,t98514),(7,t98515)])
theorem t60670_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,7,0,5,4,2] [] [] t60670 = true := by
  dsimp only [t60670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98511_ok,t98512_ok,t98513_ok,t98514_ok,t98515_ok]
  decide +kernel
def t60669 : CertTree := (.branch false t98506 [(1,t98507),(3,t98508),(4,t98509),(7,t98510)])
theorem t60669_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,8,0,5,4,2] [] [] t60669 = true := by
  dsimp only [t60669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98506_ok,t98507_ok,t98508_ok,t98509_ok,t98510_ok]
  decide +kernel
def t60668 : CertTree := (.branch false t98501 [(1,t98502),(3,t98503),(6,t98504),(7,t98505)])
theorem t60668_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,0,0,5,4,2] [] [] t60668 = true := by
  dsimp only [t60668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98501_ok,t98502_ok,t98503_ok,t98504_ok,t98505_ok]
  decide +kernel
def t60667 : CertTree := (.branch false t98496 [(1,t98497),(3,t98498),(5,t98499),(7,t98500)])
theorem t60667_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,8,0,5,4,2] [] [] t60667 = true := by
  dsimp only [t60667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98496_ok,t98497_ok,t98498_ok,t98499_ok,t98500_ok]
  decide +kernel
def t60666 : CertTree := (.branch false t98491 [(1,t98492),(3,t98493),(6,t98494),(7,t98495)])
theorem t60666_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,0,0,5,4,2] [] [] t60666 = true := by
  dsimp only [t60666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98491_ok,t98492_ok,t98493_ok,t98494_ok,t98495_ok]
  decide +kernel
def t32211 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t32211_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,7,8,5,4,2] [] [] t32211 = true := by
  decide +kernel
def t32210 : CertTree := (.advance 8 10 t60671)
theorem t32210_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,7,0,5,4,2] [] [] t32210 = true := by
  dsimp only [t32210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60671_ok]
  decide +kernel
def t32209 : CertTree := (.advance 8 10 t60670)
theorem t32209_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,7,0,5,4,2] [] [] t32209 = true := by
  dsimp only [t32209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60670_ok]
  decide +kernel
def t32208 : CertTree := (.conflictDup 2 4 8 11)
theorem t32208_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,7,0,5,4,2] [] [] t32208 = true := by
  decide +kernel
def t32207 : CertTree := (.conflictDup 1 3 8 11)
theorem t32207_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,7,0,5,4,2] [] [] t32207 = true := by
  decide +kernel
def t32206 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t32206_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,7,0,5,4,2] [8] [] t32206 = true := by
  decide +kernel
def t32205 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t32205_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,0,8,5,4,2] [] [] t32205 = true := by
  decide +kernel
def t32204 : CertTree := (.advance 8 10 t60669)
theorem t32204_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,8,0,5,4,2] [] [] t32204 = true := by
  dsimp only [t32204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60669_ok]
  decide +kernel
def t32203 : CertTree := (.advance 8 10 t60668)
theorem t32203_ok : checkTreeNode 12 85 9 [1,0,3,0,8,7,0,0,5,4,2] [] [] t32203 = true := by
  dsimp only [t32203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60668_ok]
  decide +kernel
def t32202 : CertTree := (.conflictDup 2 4 8 11)
theorem t32202_ok : checkTreeNode 12 85 9 [1,0,3,8,0,7,0,0,5,4,2] [] [] t32202 = true := by
  decide +kernel
def t32201 : CertTree := (.conflictDup 1 3 8 11)
theorem t32201_ok : checkTreeNode 12 85 9 [1,8,3,0,0,7,0,0,5,4,2] [] [] t32201 = true := by
  decide +kernel
def t32200 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t32200_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,0,0,5,4,2] [8] [] t32200 = true := by
  decide +kernel
def t32199 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t32199_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,0,8,5,4,2] [] [] t32199 = true := by
  decide +kernel
def t32198 : CertTree := (.advance 8 10 t60667)
theorem t32198_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,8,0,5,4,2] [] [] t32198 = true := by
  dsimp only [t32198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60667_ok]
  decide +kernel
def t32197 : CertTree := (.advance 8 10 t60666)
theorem t32197_ok : checkTreeNode 12 85 9 [1,0,3,0,7,8,0,0,5,4,2] [] [] t32197 = true := by
  dsimp only [t32197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60666_ok]
  decide +kernel
def t32196 : CertTree := (.conflictDup 2 4 8 11)
theorem t32196_ok : checkTreeNode 12 85 9 [1,0,3,8,7,0,0,0,5,4,2] [] [] t32196 = true := by
  decide +kernel
def t32195 : CertTree := (.conflictDup 1 3 8 11)
theorem t32195_ok : checkTreeNode 12 85 9 [1,8,3,0,7,0,0,0,5,4,2] [] [] t32195 = true := by
  decide +kernel
def t32194 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t32194_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,0,0,5,4,2] [8] [] t32194 = true := by
  decide +kernel
def t16144 : CertTree := (.dual 10000 [(111,p 0x5d744d1883122082),(1111,p 0x4d13cd1483122082),(667,p 0x113cd14840e1882),(111,p 0x1a294a)] [])
theorem t16144_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,0,7,5,4,2] [] [] t16144 = true := by
  decide +kernel
def t16143 : CertTree := (.branch false t32206 [(1,t32207),(3,t32208),(4,t32209),(5,t32210),(7,t32211)])
theorem t16143_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,7,0,5,4,2] [] [] t16143 = true := by
  dsimp only [t16143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32206_ok,t32207_ok,t32208_ok,t32209_ok,t32210_ok,t32211_ok]
  decide +kernel
def t16142 : CertTree := (.branch false t32200 [(1,t32201),(3,t32202),(4,t32203),(6,t32204),(7,t32205)])
theorem t16142_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,0,0,5,4,2] [] [] t16142 = true := by
  dsimp only [t16142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32200_ok,t32201_ok,t32202_ok,t32203_ok,t32204_ok,t32205_ok]
  decide +kernel
def t16141 : CertTree := (.branch false t32194 [(1,t32195),(3,t32196),(5,t32197),(6,t32198),(7,t32199)])
theorem t16141_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,0,0,5,4,2] [] [] t16141 = true := by
  dsimp only [t16141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32194_ok,t32195_ok,t32196_ok,t32197_ok,t32198_ok,t32199_ok]
  decide +kernel
def t16140 : CertTree := (.dual 8 [(1,p 0xba689e314814a3122082),(1,p 0x113cd14a50a1082),(1,p 0x79a294a)] [])
theorem t16140_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,0,0,5,4,2] [] [] t16140 = true := by
  decide +kernel
def t16139 : CertTree := (.conflictDup 0 3 8 11)
theorem t16139_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,0,0,5,4,2] [] [] t16139 = true := by
  decide +kernel
def t16138 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t16138_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,0,0,5,4,2] [7] [] t16138 = true := by
  decide +kernel
def t7438 : CertTree := (.branch false t16138 [(1,t16139),(3,t16140),(4,t16141),(5,t16142),(6,t16143),(7,t16144)])
theorem t7438_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,0,5,4,2] [] [] t7438 = true := by
  dsimp only [t7438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16138_ok,t16139_ok,t16140_ok,t16141_ok,t16142_ok,t16143_ok,t16144_ok]
  decide +kernel
def t2913 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t2913_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,0,0,0,2] [5] [] t2913 = true := by
  decide +kernel
def t2895 : CertTree := (.advance 9 11 t7438)
theorem t2895_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,5,4,2] [] [] t2895 = true := by
  dsimp only [t2895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7438_ok]
  decide +kernel
end Pure12L85
