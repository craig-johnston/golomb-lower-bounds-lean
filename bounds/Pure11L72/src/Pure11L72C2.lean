import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t115389 : CertTree := (.conflictDup 4 6 7 9)
theorem t115389_ok : checkTreeNode 11 72 11 [1,0,3,2,10,6,8,9,7,4] [] [] t115389 = true := by
  decide +kernel
def t115388 : CertTree := (.conflictDup 0 2 8 10)
theorem t115388_ok : checkTreeNode 11 72 11 [1,10,3,2,0,6,8,9,7,4] [] [] t115388 = true := by
  decide +kernel
def t115387 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115387_ok : checkTreeNode 11 72 11 [1,0,3,2,0,6,8,9,7,4] [10] [] t115387 = true := by
  decide +kernel
def t115386 : CertTree := (.conflictDup 3 5 8 10)
theorem t115386_ok : checkTreeNode 11 72 11 [1,0,3,2,10,6,7,9,8,4] [] [] t115386 = true := by
  decide +kernel
def t115385 : CertTree := (.conflictDup 0 4 6 8)
theorem t115385_ok : checkTreeNode 11 72 11 [1,10,3,2,0,6,7,9,8,4] [] [] t115385 = true := by
  decide +kernel
def t115384 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t115384_ok : checkTreeNode 11 72 11 [1,0,3,2,0,6,7,9,8,4] [10] [] t115384 = true := by
  decide +kernel
def t76824 : CertTree := (.conflictDup 5 7 7 9)
theorem t76824_ok : checkTreeNode 11 72 10 [1,0,3,2,0,8,7,9,6,4] [] [] t76824 = true := by
  decide +kernel
def t76823 : CertTree := (.dual 10002 [(833,p 0x2a520e2106122082),(834,p 0x152507122082)] [])
theorem t76823_ok : checkTreeNode 11 72 10 [1,0,3,2,9,8,7,0,6,4] [] [] t76823 = true := by
  decide +kernel
def t76822 : CertTree := (.conflictDup 0 2 8 10)
theorem t76822_ok : checkTreeNode 11 72 10 [1,9,3,2,0,8,7,0,6,4] [] [] t76822 = true := by
  decide +kernel
def t76821 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76821_ok : checkTreeNode 11 72 10 [1,0,3,2,0,8,7,0,6,4] [9] [] t76821 = true := by
  decide +kernel
def t76820 : CertTree := (.conflictDup 5 7 7 9)
theorem t76820_ok : checkTreeNode 11 72 10 [1,0,3,2,0,7,8,9,6,4] [] [] t76820 = true := by
  decide +kernel
def t76819 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t76819_ok : checkTreeNode 11 72 10 [1,0,3,2,9,7,8,0,6,4] [] [] t76819 = true := by
  decide +kernel
def t76818 : CertTree := (.conflictDup 0 2 8 10)
theorem t76818_ok : checkTreeNode 11 72 10 [1,9,3,2,0,7,8,0,6,4] [] [] t76818 = true := by
  decide +kernel
def t76817 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76817_ok : checkTreeNode 11 72 10 [1,0,3,2,0,7,8,0,6,4] [9] [] t76817 = true := by
  decide +kernel
def t76816 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t76816_ok : checkTreeNode 11 72 10 [1,0,3,2,0,8,6,9,7,4] [] [] t76816 = true := by
  decide +kernel
def t76815 : CertTree := (.conflictDup 3 5 8 10)
theorem t76815_ok : checkTreeNode 11 72 10 [1,0,3,2,9,8,6,0,7,4] [] [] t76815 = true := by
  decide +kernel
def t76814 : CertTree := (.conflictDup 1 4 5 7)
theorem t76814_ok : checkTreeNode 11 72 10 [1,9,3,2,0,8,6,0,7,4] [] [] t76814 = true := by
  decide +kernel
def t76813 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76813_ok : checkTreeNode 11 72 10 [1,0,3,2,0,8,6,0,7,4] [9] [] t76813 = true := by
  decide +kernel
def t76812 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t76812_ok : checkTreeNode 11 72 10 [1,0,3,2,0,7,6,9,8,4] [] [] t76812 = true := by
  decide +kernel
def t76811 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t76811_ok : checkTreeNode 11 72 10 [1,0,3,2,9,7,6,0,8,4] [] [] t76811 = true := by
  decide +kernel
def t76810 : CertTree := (.conflictDup 1 3 8 10)
theorem t76810_ok : checkTreeNode 11 72 10 [1,9,3,2,0,7,6,0,8,4] [] [] t76810 = true := by
  decide +kernel
def t76809 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76809_ok : checkTreeNode 11 72 10 [1,0,3,2,0,7,6,0,8,4] [9] [] t76809 = true := by
  decide +kernel
def t76808 : CertTree := (.branch false t115387 [(1,t115388),(4,t115389)])
theorem t76808_ok : checkTreeNode 11 72 10 [1,0,3,2,0,6,8,9,7,4] [] [] t76808 = true := by
  dsimp only [t76808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115387_ok,t115388_ok,t115389_ok]
  decide +kernel
def t76807 : CertTree := (.conflictDup 3 5 8 10)
theorem t76807_ok : checkTreeNode 11 72 10 [1,0,3,2,9,6,8,0,7,4] [] [] t76807 = true := by
  decide +kernel
def t76806 : CertTree := (.conflictDup 1 4 5 7)
theorem t76806_ok : checkTreeNode 11 72 10 [1,9,3,2,0,6,8,0,7,4] [] [] t76806 = true := by
  decide +kernel
def t76805 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76805_ok : checkTreeNode 11 72 10 [1,0,3,2,0,6,8,0,7,4] [9] [] t76805 = true := by
  decide +kernel
def t76804 : CertTree := (.branch false t115384 [(1,t115385),(4,t115386)])
theorem t76804_ok : checkTreeNode 11 72 10 [1,0,3,2,0,6,7,9,8,4] [] [] t76804 = true := by
  dsimp only [t76804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115384_ok,t115385_ok,t115386_ok]
  decide +kernel
def t76803 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t76803_ok : checkTreeNode 11 72 10 [1,0,3,2,9,6,7,0,8,4] [] [] t76803 = true := by
  decide +kernel
def t76802 : CertTree := (.conflictDup 1 3 8 10)
theorem t76802_ok : checkTreeNode 11 72 10 [1,9,3,2,0,6,7,0,8,4] [] [] t76802 = true := by
  decide +kernel
def t76801 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76801_ok : checkTreeNode 11 72 10 [1,0,3,2,0,6,7,0,8,4] [9] [] t76801 = true := by
  decide +kernel
def t43721 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t43721_ok : checkTreeNode 11 72 9 [1,0,3,2,0,0,7,8,6,4] [] [] t43721 = true := by
  decide +kernel
def t43720 : CertTree := (.branch false t76821 [(1,t76822),(4,t76823),(7,t76824)])
theorem t43720_ok : checkTreeNode 11 72 9 [1,0,3,2,0,8,7,0,6,4] [] [] t43720 = true := by
  dsimp only [t43720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76821_ok,t76822_ok,t76823_ok,t76824_ok]
  decide +kernel
def t43719 : CertTree := (.conflictDup 3 5 8 10)
theorem t43719_ok : checkTreeNode 11 72 9 [1,0,3,2,8,0,7,0,6,4] [] [] t43719 = true := by
  decide +kernel
def t43718 : CertTree := (.dual 5 [(1,p 0x54941c7962948),(3,p 0x1a294a)] [])
theorem t43718_ok : checkTreeNode 11 72 9 [1,8,3,2,0,0,7,0,6,4] [] [] t43718 = true := by
  decide +kernel
def t43717 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t43717_ok : checkTreeNode 11 72 9 [1,0,3,2,0,0,7,0,6,4] [8] [] t43717 = true := by
  decide +kernel
def t43716 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t43716_ok : checkTreeNode 11 72 9 [1,0,3,2,0,7,0,8,6,4] [] [] t43716 = true := by
  decide +kernel
def t43715 : CertTree := (.branch false t76817 [(1,t76818),(4,t76819),(7,t76820)])
theorem t43715_ok : checkTreeNode 11 72 9 [1,0,3,2,0,7,8,0,6,4] [] [] t43715 = true := by
  dsimp only [t43715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76817_ok,t76818_ok,t76819_ok,t76820_ok]
  decide +kernel
def t43714 : CertTree := (.conflictDup 3 5 8 10)
theorem t43714_ok : checkTreeNode 11 72 9 [1,0,3,2,8,7,0,0,6,4] [] [] t43714 = true := by
  decide +kernel
def t43713 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t43713_ok : checkTreeNode 11 72 9 [1,8,3,2,0,7,0,0,6,4] [] [] t43713 = true := by
  decide +kernel
def t43712 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43712_ok : checkTreeNode 11 72 9 [1,0,3,2,0,7,0,0,6,4] [8] [] t43712 = true := by
  decide +kernel
def t43711 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t43711_ok : checkTreeNode 11 72 9 [1,0,3,2,0,0,6,8,7,4] [] [] t43711 = true := by
  decide +kernel
def t43710 : CertTree := (.branch false t76813 [(1,t76814),(4,t76815),(7,t76816)])
theorem t43710_ok : checkTreeNode 11 72 9 [1,0,3,2,0,8,6,0,7,4] [] [] t43710 = true := by
  dsimp only [t43710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76813_ok,t76814_ok,t76815_ok,t76816_ok]
  decide +kernel
def t43709 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t43709_ok : checkTreeNode 11 72 9 [1,0,3,2,8,0,6,0,7,4] [] [] t43709 = true := by
  decide +kernel
def t43708 : CertTree := (.conflictDup 1 3 8 10)
theorem t43708_ok : checkTreeNode 11 72 9 [1,8,3,2,0,0,6,0,7,4] [] [] t43708 = true := by
  decide +kernel
def t43707 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t43707_ok : checkTreeNode 11 72 9 [1,0,3,2,0,0,6,0,7,4] [8] [] t43707 = true := by
  decide +kernel
def t43706 : CertTree := (.branch false t76809 [(1,t76810),(4,t76811),(7,t76812)])
theorem t43706_ok : checkTreeNode 11 72 9 [1,0,3,2,0,7,6,0,8,4] [] [] t43706 = true := by
  dsimp only [t43706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76809_ok,t76810_ok,t76811_ok,t76812_ok]
  decide +kernel
def t43705 : CertTree := (.dual 10002 [(417,p 0x54a4a0524e25261e314818a3122082),(416,p 0x2a525029271e314818a3122082),(417,p 0x2a525029271a314818a3122082),(417,p 0x2a525025271a294814a3122082)] [])
theorem t43705_ok : checkTreeNode 11 72 9 [1,0,3,2,0,7,6,8,0,4] [] [] t43705 = true := by
  decide +kernel
def t43704 : CertTree := (.conflictDup 2 5 5 7)
theorem t43704_ok : checkTreeNode 11 72 9 [1,0,3,2,8,7,6,0,0,4] [] [] t43704 = true := by
  decide +kernel
def t43703 : CertTree := (.conflictDup 1 4 5 7)
theorem t43703_ok : checkTreeNode 11 72 9 [1,8,3,2,0,7,6,0,0,4] [] [] t43703 = true := by
  decide +kernel
def t43702 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43702_ok : checkTreeNode 11 72 9 [1,0,3,2,0,7,6,0,0,4] [8] [] t43702 = true := by
  decide +kernel
def t43701 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t43701_ok : checkTreeNode 11 72 9 [1,0,3,2,0,6,0,8,7,4] [] [] t43701 = true := by
  decide +kernel
def t43700 : CertTree := (.branch false t76805 [(1,t76806),(4,t76807),(7,t76808)])
theorem t43700_ok : checkTreeNode 11 72 9 [1,0,3,2,0,6,8,0,7,4] [] [] t43700 = true := by
  dsimp only [t43700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76805_ok,t76806_ok,t76807_ok,t76808_ok]
  decide +kernel
def t43699 : CertTree := (.dual 10005 [(455,p 0x2aa94730839439c81ce31a3082),(909,p 0xaa241cc1ce5122082),(909,p 0x4210)] [])
theorem t43699_ok : checkTreeNode 11 72 9 [1,0,3,2,8,6,0,0,7,4] [] [] t43699 = true := by
  decide +kernel
def t43698 : CertTree := (.conflictDup 1 3 8 10)
theorem t43698_ok : checkTreeNode 11 72 9 [1,8,3,2,0,6,0,0,7,4] [] [] t43698 = true := by
  decide +kernel
def t43697 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43697_ok : checkTreeNode 11 72 9 [1,0,3,2,0,6,0,0,7,4] [8] [] t43697 = true := by
  decide +kernel
def t43696 : CertTree := (.branch false t76801 [(1,t76802),(4,t76803),(7,t76804)])
theorem t43696_ok : checkTreeNode 11 72 9 [1,0,3,2,0,6,7,0,8,4] [] [] t43696 = true := by
  dsimp only [t43696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76801_ok,t76802_ok,t76803_ok,t76804_ok]
  decide +kernel
def t43695 : CertTree := (.dual 10002 [(417,p 0x54a4a0524e25261e314818a3122082),(416,p 0x2a525029271e314818a3122082),(417,p 0x2a525029271a314818a3122082),(417,p 0x2a525025271a294814a3122082)] [])
theorem t43695_ok : checkTreeNode 11 72 9 [1,0,3,2,0,6,7,8,0,4] [] [] t43695 = true := by
  decide +kernel
def t43694 : CertTree := (.conflictDup 2 5 5 7)
theorem t43694_ok : checkTreeNode 11 72 9 [1,0,3,2,8,6,7,0,0,4] [] [] t43694 = true := by
  decide +kernel
def t43693 : CertTree := (.conflictDup 1 4 5 7)
theorem t43693_ok : checkTreeNode 11 72 9 [1,8,3,2,0,6,7,0,0,4] [] [] t43693 = true := by
  decide +kernel
def t43692 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43692_ok : checkTreeNode 11 72 9 [1,0,3,2,0,6,7,0,0,4] [8] [] t43692 = true := by
  decide +kernel
def t21309 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t21309_ok : checkTreeNode 11 72 8 [1,0,3,2,0,0,0,7,6,4] [] [] t21309 = true := by
  decide +kernel
def t21308 : CertTree := (.branch false t43717 [(1,t43718),(4,t43719),(5,t43720),(7,t43721)])
theorem t21308_ok : checkTreeNode 11 72 8 [1,0,3,2,0,0,7,0,6,4] [] [] t21308 = true := by
  dsimp only [t21308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43717_ok,t43718_ok,t43719_ok,t43720_ok,t43721_ok]
  decide +kernel
def t21307 : CertTree := (.branch false t43712 [(1,t43713),(4,t43714),(6,t43715),(7,t43716)])
theorem t21307_ok : checkTreeNode 11 72 8 [1,0,3,2,0,7,0,0,6,4] [] [] t21307 = true := by
  dsimp only [t21307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43712_ok,t43713_ok,t43714_ok,t43715_ok,t43716_ok]
  decide +kernel
def t21306 : CertTree := (.dual 8 [(1,p 0x5553c7314398818c3162882),(1,p 0x99e318c)] [])
theorem t21306_ok : checkTreeNode 11 72 8 [1,0,3,2,7,0,0,0,6,4] [] [] t21306 = true := by
  decide +kernel
def t21305 : CertTree := (.conflictDup 1 3 8 10)
theorem t21305_ok : checkTreeNode 11 72 8 [1,7,3,2,0,0,0,0,6,4] [] [] t21305 = true := by
  decide +kernel
def t21304 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t21304_ok : checkTreeNode 11 72 8 [1,0,3,2,0,0,0,0,6,4] [7] [] t21304 = true := by
  decide +kernel
def t21303 : CertTree := (.branch false t43707 [(1,t43708),(4,t43709),(5,t43710),(7,t43711)])
theorem t21303_ok : checkTreeNode 11 72 8 [1,0,3,2,0,0,6,0,7,4] [] [] t21303 = true := by
  dsimp only [t21303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43707_ok,t43708_ok,t43709_ok,t43710_ok,t43711_ok]
  decide +kernel
def t21302 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t21302_ok : checkTreeNode 11 72 8 [1,0,3,2,0,0,6,7,0,4] [] [] t21302 = true := by
  decide +kernel
def t21301 : CertTree := (.branch false t43702 [(1,t43703),(4,t43704),(7,t43705),(8,t43706)])
theorem t21301_ok : checkTreeNode 11 72 8 [1,0,3,2,0,7,6,0,0,4] [] [] t21301 = true := by
  dsimp only [t21301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43702_ok,t43703_ok,t43704_ok,t43705_ok,t43706_ok]
  decide +kernel
def t21300 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t21300_ok : checkTreeNode 11 72 8 [1,0,3,2,7,0,6,0,0,4] [] [] t21300 = true := by
  decide +kernel
def t21299 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21299_ok : checkTreeNode 11 72 8 [1,7,3,2,0,0,6,0,0,4] [] [] t21299 = true := by
  decide +kernel
def t21298 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t21298_ok : checkTreeNode 11 72 8 [1,0,3,2,0,0,6,0,0,4] [7] [] t21298 = true := by
  decide +kernel
def t21297 : CertTree := (.branch false t43697 [(1,t43698),(4,t43699),(6,t43700),(7,t43701)])
theorem t21297_ok : checkTreeNode 11 72 8 [1,0,3,2,0,6,0,0,7,4] [] [] t21297 = true := by
  dsimp only [t21297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43697_ok,t43698_ok,t43699_ok,t43700_ok,t43701_ok]
  decide +kernel
def t21296 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61a314818a3122082),(1666,p 0x94a439ce)] [])
theorem t21296_ok : checkTreeNode 11 72 8 [1,0,3,2,0,6,0,7,0,4] [] [] t21296 = true := by
  decide +kernel
def t21295 : CertTree := (.branch false t43692 [(1,t43693),(4,t43694),(7,t43695),(8,t43696)])
theorem t21295_ok : checkTreeNode 11 72 8 [1,0,3,2,0,6,7,0,0,4] [] [] t21295 = true := by
  dsimp only [t21295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43692_ok,t43693_ok,t43694_ok,t43695_ok,t43696_ok]
  decide +kernel
def t21294 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t21294_ok : checkTreeNode 11 72 8 [1,0,3,2,7,6,0,0,0,4] [] [] t21294 = true := by
  decide +kernel
def t21293 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t21293_ok : checkTreeNode 11 72 8 [1,7,3,2,0,6,0,0,0,4] [] [] t21293 = true := by
  decide +kernel
def t21292 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21292_ok : checkTreeNode 11 72 8 [1,0,3,2,0,6,0,0,0,4] [7] [] t21292 = true := by
  decide +kernel
def t7884 : CertTree := (.branch false t21304 [(1,t21305),(4,t21306),(5,t21307),(6,t21308),(7,t21309)])
theorem t7884_ok : checkTreeNode 11 72 7 [1,0,3,2,0,0,0,0,6,4] [] [] t7884 = true := by
  dsimp only [t7884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21304_ok,t21305_ok,t21306_ok,t21307_ok,t21308_ok,t21309_ok]
  decide +kernel
def t7883 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t7883_ok : checkTreeNode 11 72 7 [1,0,3,2,0,0,0,6,0,4] [] [] t7883 = true := by
  decide +kernel
def t7882 : CertTree := (.branch false t21298 [(1,t21299),(4,t21300),(5,t21301),(7,t21302),(8,t21303)])
theorem t7882_ok : checkTreeNode 11 72 7 [1,0,3,2,0,0,6,0,0,4] [] [] t7882 = true := by
  dsimp only [t7882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21298_ok,t21299_ok,t21300_ok,t21301_ok,t21302_ok,t21303_ok]
  decide +kernel
def t7881 : CertTree := (.branch false t21292 [(1,t21293),(4,t21294),(6,t21295),(7,t21296),(8,t21297)])
theorem t7881_ok : checkTreeNode 11 72 7 [1,0,3,2,0,6,0,0,0,4] [] [] t7881 = true := by
  dsimp only [t7881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21292_ok,t21293_ok,t21294_ok,t21295_ok,t21296_ok,t21297_ok]
  decide +kernel
def t7880 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t7880_ok : checkTreeNode 11 72 7 [1,0,3,2,6,0,0,0,0,4] [] [] t7880 = true := by
  decide +kernel
def t7879 : CertTree := (.dual 10000 [(263,p 0x155554cf1ca40e51852882942),(921,p 0x5555513462903146),(132,p 0x5554cf3462903146),(263,p 0x55344f2c52902946),(526,p 0x25291e318c),(132,p 0x94a4318c),(526,p 0x4a52)] [])
theorem t7879_ok : checkTreeNode 11 72 7 [1,6,3,2,0,0,0,0,0,4] [] [] t7879 = true := by
  decide +kernel
def t7878 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t7878_ok : checkTreeNode 11 72 7 [1,0,3,2,0,0,0,0,0,4] [6] [] t7878 = true := by
  decide +kernel
def t2264 : CertTree := (.branch false t7878 [(1,t7879),(4,t7880),(5,t7881),(6,t7882),(7,t7883),(8,t7884)])
theorem t2264_ok : checkTreeNode 11 72 6 [1,0,3,2,0,0,0,0,0,4] [] [] t2264 = true := by
  dsimp only [t2264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7878_ok,t7879_ok,t7880_ok,t7881_ok,t7882_ok,t7883_ok,t7884_ok]
  decide +kernel
def t456 : CertTree := (.advance 2 4 t2264)
theorem t456_ok : checkTreeNode 11 72 5 [1,0,3,2,0,0,0,0,0,4] [] [] t456 = true := by
  dsimp only [t456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2264_ok]
  decide +kernel
def t455 : CertTree := (.dual 10000 [(385,p 0x54a524aaa99e39481ca3162882),(1153,p 0x54a524aa689a314814a3122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t455_ok : checkTreeNode 11 72 5 [1,0,3,2,0,0,0,0,4,0] [] [] t455 = true := by
  decide +kernel
def t454 : CertTree := (.dual 10002 [(833,p 0x55529282a99a314818a3122082),(834,p 0x55529282689a314814a3122082)] [])
theorem t454_ok : checkTreeNode 11 72 5 [1,0,3,2,0,0,0,4,0,0] [] [] t454 = true := by
  decide +kernel
def t453 : CertTree := (.dual 10000 [(263,p 0x55554a41c99e39481ca3162882),(921,p 0x55554a41c89a314818a3122082),(132,p 0x55554941c79a314818a3122082),(263,p 0x5554c841c796294814a3122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t453_ok : checkTreeNode 11 72 5 [1,0,3,2,0,0,4,0,0,0] [] [] t453 = true := by
  decide +kernel
def t452 : CertTree := (.dual 10000 [(263,p 0x55555524e61e39481ca3162882),(921,p 0x55555520e61a314818a3122082),(132,p 0x5555531ce61a314818a3122082),(263,p 0x5554d11ce616294814a3122082),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t452_ok : checkTreeNode 11 72 5 [1,0,3,2,0,4,0,0,0,0] [] [] t452 = true := by
  decide +kernel
def t451 : CertTree := (.dual 10000 [(263,p 0x5555554c731439881cc3162882),(921,p 0x555555446314318818c3122082),(132,p 0x5555533c6314318818c3122082),(263,p 0x5554d11cc6122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t451_ok : checkTreeNode 11 72 5 [1,0,3,2,4,0,0,0,0,0] [] [] t451 = true := by
  decide +kernel
def t450 : CertTree := (.conflictDup 0 2 2 4)
theorem t450_ok : checkTreeNode 11 72 5 [1,4,3,2,0,0,0,0,0,0] [] [] t450 = true := by
  decide +kernel
def t449 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394818a3162882),(2,p 0xaaaaaa89e314814a3122082),(2,p 0x55554f3cd14a40e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t449_ok : checkTreeNode 11 72 5 [1,0,3,2,0,0,0,0,0,0] [4] [] t449 = true := by
  decide +kernel
def t94 : CertTree := (.dual 30 [(1,p 0x1555529072a89e6962882),(2,p 0x1555529072279a5922082),(2,p 0x55529081e69638e1882),(1,p 0x2a525234b10840a1082),(9,p 0x5294)] [])
theorem t94_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,2,0,0,0] [3] [] t94 = true := by
  decide +kernel
def t85 : CertTree := (.dual 30 [(1,p 0x1555554a39889e6962882),(2,p 0x1555554839879a5922082),(2,p 0x155553c739869638e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t85_ok : checkTreeNode 11 72 4 [1,0,0,0,0,2,0,0,0,0] [3] [] t85 = true := by
  decide +kernel
def t76 : CertTree := (.dual 30 [(1,p 0x1555555520c51e6962882),(2,p 0x155555511cc51a5922082),(2,p 0x155553cf18c51638e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t76_ok : checkTreeNode 11 72 4 [1,0,0,0,2,0,0,0,0,0] [3] [] t76 = true := by
  decide +kernel
def t69 : CertTree := (.branch false t449 [(1,t450),(4,t451),(5,t452),(6,t453),(7,t454),(8,t455),(9,t456)])
theorem t69_ok : checkTreeNode 11 72 4 [1,0,3,2,0,0,0,0,0,0] [] [] t69 = true := by
  dsimp only [t69, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t449_ok,t450_ok,t451_ok,t452_ok,t453_ok,t454_ok,t455_ok,t456_ok]
  decide +kernel
end Pure11L72
