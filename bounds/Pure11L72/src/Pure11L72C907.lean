import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228253 : CertTree := (.conflictDup 2 5 6 10)
theorem t228253_ok : checkTreeNode 11 72 16 [4,10,15,1,6,12,9,8,3,2] [] [] t228253 = true := by
  decide +kernel
def t228252 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228252_ok : checkTreeNode 11 72 16 [4,10,0,1,6,12,9,8,3,2] [15] [] t228252 = true := by
  decide +kernel
def t225303 : CertTree := (.branch false t228252 [(2,t228253)])
theorem t225303_ok : checkTreeNode 11 72 15 [4,10,0,1,6,12,9,8,3,2] [] [] t225303 = true := by
  dsimp only [t225303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228252_ok,t228253_ok]
  decide +kernel
def t225302 : CertTree := (.conflictDup 2 4 7 10)
theorem t225302_ok : checkTreeNode 11 72 15 [4,8,14,1,6,11,9,10,3,2] [] [] t225302 = true := by
  decide +kernel
def t225301 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225301_ok : checkTreeNode 11 72 15 [4,8,0,1,6,11,9,10,3,2] [14] [] t225301 = true := by
  decide +kernel
def t219161 : CertTree := (.advance 0 2 t225303)
theorem t219161_ok : checkTreeNode 11 72 14 [4,10,0,1,6,12,9,8,3,2] [] [] t219161 = true := by
  dsimp only [t219161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225303_ok]
  decide +kernel
def t219160 : CertTree := (.conflictDup 2 5 7 10)
theorem t219160_ok : checkTreeNode 11 72 14 [4,10,11,1,6,9,8,13,3,2] [] [] t219160 = true := by
  decide +kernel
def t219159 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t219159_ok : checkTreeNode 11 72 14 [4,10,11,1,6,9,8,0,3,2] [13] [] t219159 = true := by
  decide +kernel
def t219158 : CertTree := (.conflictDup 0 4 6 10)
theorem t219158_ok : checkTreeNode 11 72 14 [4,13,8,1,6,12,10,11,3,2] [] [] t219158 = true := by
  decide +kernel
def t219157 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t219157_ok : checkTreeNode 11 72 14 [4,0,8,1,6,12,10,11,3,2] [13] [] t219157 = true := by
  decide +kernel
def t219156 : CertTree := (.branch false t225301 [(2,t225302)])
theorem t219156_ok : checkTreeNode 11 72 14 [4,8,0,1,6,11,9,10,3,2] [] [] t219156 = true := by
  dsimp only [t219156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225301_ok,t225302_ok]
  decide +kernel
def t219155 : CertTree := (.conflictDup 2 6 6 9)
theorem t219155_ok : checkTreeNode 11 72 14 [4,0,6,1,10,8,13,9,3,2] [] [] t219155 = true := by
  decide +kernel
def t219154 : CertTree := (.conflictDup 1 3 3 6)
theorem t219154_ok : checkTreeNode 11 72 14 [4,13,6,1,10,8,0,9,3,2] [] [] t219154 = true := by
  decide +kernel
def t219153 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t219153_ok : checkTreeNode 11 72 14 [4,0,6,1,10,8,0,9,3,2] [13] [] t219153 = true := by
  decide +kernel
def t219152 : CertTree := (.conflictDup 1 5 6 10)
theorem t219152_ok : checkTreeNode 11 72 14 [4,13,6,1,8,10,12,11,3,2] [] [] t219152 = true := by
  decide +kernel
def t219151 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t219151_ok : checkTreeNode 11 72 14 [4,0,6,1,8,10,12,11,3,2] [13] [] t219151 = true := by
  decide +kernel
def t205621 : CertTree := (.advance 7 10 t219161)
theorem t205621_ok : checkTreeNode 11 72 13 [4,10,0,1,6,12,9,8,3,2] [] [] t205621 = true := by
  dsimp only [t205621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219161_ok]
  decide +kernel
def t205620 : CertTree := (.conflictDup 2 4 7 10)
theorem t205620_ok : checkTreeNode 11 72 13 [4,10,12,1,6,0,9,8,3,2] [] [] t205620 = true := by
  decide +kernel
def t205619 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205619_ok : checkTreeNode 11 72 13 [4,10,0,1,6,0,9,8,3,2] [12] [] t205619 = true := by
  decide +kernel
def t205618 : CertTree := (.branch false t219159 [(7,t219160)])
theorem t205618_ok : checkTreeNode 11 72 13 [4,10,11,1,6,9,8,0,3,2] [] [] t205618 = true := by
  dsimp only [t205618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219159_ok,t219160_ok]
  decide +kernel
def t205617 : CertTree := (.conflictDup 4 6 7 10)
theorem t205617_ok : checkTreeNode 11 72 13 [4,0,9,1,6,11,8,12,3,2] [] [] t205617 = true := by
  decide +kernel
def t205616 : CertTree := (.conflictDup 0 3 4 7)
theorem t205616_ok : checkTreeNode 11 72 13 [4,12,9,1,6,11,8,0,3,2] [] [] t205616 = true := by
  decide +kernel
def t205615 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205615_ok : checkTreeNode 11 72 13 [4,0,9,1,6,11,8,0,3,2] [12] [] t205615 = true := by
  decide +kernel
def t205614 : CertTree := (.conflictDup 0 2 7 9)
theorem t205614_ok : checkTreeNode 11 72 13 [4,11,9,1,6,0,8,12,3,2] [] [] t205614 = true := by
  decide +kernel
def t205613 : CertTree := (.conflictDup 1 3 5 7)
theorem t205613_ok : checkTreeNode 11 72 13 [4,11,9,1,6,12,8,0,3,2] [] [] t205613 = true := by
  decide +kernel
def t205612 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205612_ok : checkTreeNode 11 72 13 [4,11,9,1,6,0,8,0,3,2] [12] [] t205612 = true := by
  decide +kernel
def t205611 : CertTree := (.conflictDup 2 5 7 10)
theorem t205611_ok : checkTreeNode 11 72 13 [4,9,10,1,6,0,8,12,3,2] [] [] t205611 = true := by
  decide +kernel
def t205610 : CertTree := (.conflictDup 1 4 5 7)
theorem t205610_ok : checkTreeNode 11 72 13 [4,9,10,1,6,12,8,0,3,2] [] [] t205610 = true := by
  decide +kernel
def t205609 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205609_ok : checkTreeNode 11 72 13 [4,9,10,1,6,0,8,0,3,2] [12] [] t205609 = true := by
  decide +kernel
def t205608 : CertTree := (.branch false t219157 [(1,t219158)])
theorem t205608_ok : checkTreeNode 11 72 13 [4,0,8,1,6,12,10,11,3,2] [] [] t205608 = true := by
  dsimp only [t205608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219157_ok,t219158_ok]
  decide +kernel
def t205607 : CertTree := (.conflictDup 0 2 7 10)
theorem t205607_ok : checkTreeNode 11 72 13 [4,12,8,1,6,0,10,11,3,2] [] [] t205607 = true := by
  decide +kernel
def t205606 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t205606_ok : checkTreeNode 11 72 13 [4,0,8,1,6,0,10,11,3,2] [12] [] t205606 = true := by
  decide +kernel
def t205605 : CertTree := (.advance 7 9 t219156)
theorem t205605_ok : checkTreeNode 11 72 13 [4,8,0,1,6,11,9,10,3,2] [] [] t205605 = true := by
  dsimp only [t205605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219156_ok]
  decide +kernel
def t205604 : CertTree := (.conflictDup 3 5 7 10)
theorem t205604_ok : checkTreeNode 11 72 13 [4,0,6,1,12,10,9,8,3,2] [] [] t205604 = true := by
  decide +kernel
def t205603 : CertTree := (.conflictDup 0 3 6 10)
theorem t205603_ok : checkTreeNode 11 72 13 [4,12,6,1,0,10,9,8,3,2] [] [] t205603 = true := by
  decide +kernel
def t205602 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t205602_ok : checkTreeNode 11 72 13 [4,0,6,1,0,10,9,8,3,2] [12] [] t205602 = true := by
  decide +kernel
def t205601 : CertTree := (.conflictDup 3 5 7 10)
theorem t205601_ok : checkTreeNode 11 72 13 [4,0,6,1,12,9,10,8,3,2] [] [] t205601 = true := by
  decide +kernel
def t205600 : CertTree := (.conflictDup 0 4 6 10)
theorem t205600_ok : checkTreeNode 11 72 13 [4,12,6,1,0,9,10,8,3,2] [] [] t205600 = true := by
  decide +kernel
def t205599 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t205599_ok : checkTreeNode 11 72 13 [4,0,6,1,0,9,10,8,3,2] [12] [] t205599 = true := by
  decide +kernel
def t205598 : CertTree := (.conflictDup 4 6 6 8)
theorem t205598_ok : checkTreeNode 11 72 13 [4,0,6,1,9,11,8,12,3,2] [] [] t205598 = true := by
  decide +kernel
def t205597 : CertTree := (.conflictDup 1 4 5 7)
theorem t205597_ok : checkTreeNode 11 72 13 [4,12,6,1,9,11,8,0,3,2] [] [] t205597 = true := by
  decide +kernel
def t205596 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205596_ok : checkTreeNode 11 72 13 [4,0,6,1,9,11,8,0,3,2] [12] [] t205596 = true := by
  decide +kernel
def t205595 : CertTree := (.branch false t219153 [(1,t219154),(6,t219155)])
theorem t205595_ok : checkTreeNode 11 72 13 [4,0,6,1,10,8,0,9,3,2] [] [] t205595 = true := by
  dsimp only [t205595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219153_ok,t219154_ok,t219155_ok]
  decide +kernel
def t205594 : CertTree := (.conflictDup 4 6 7 10)
theorem t205594_ok : checkTreeNode 11 72 13 [4,0,6,1,9,8,11,12,3,2] [] [] t205594 = true := by
  decide +kernel
def t205593 : CertTree := (.conflictDup 1 4 5 7)
theorem t205593_ok : checkTreeNode 11 72 13 [4,12,6,1,9,8,11,0,3,2] [] [] t205593 = true := by
  decide +kernel
def t205592 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205592_ok : checkTreeNode 11 72 13 [4,0,6,1,9,8,11,0,3,2] [12] [] t205592 = true := by
  decide +kernel
def t205591 : CertTree := (.conflictDup 3 6 6 8)
theorem t205591_ok : checkTreeNode 11 72 13 [4,0,6,1,8,12,10,11,3,2] [] [] t205591 = true := by
  decide +kernel
def t205590 : CertTree := (.conflictDup 0 2 7 10)
theorem t205590_ok : checkTreeNode 11 72 13 [4,12,6,1,8,0,10,11,3,2] [] [] t205590 = true := by
  decide +kernel
def t205589 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t205589_ok : checkTreeNode 11 72 13 [4,0,6,1,8,0,10,11,3,2] [12] [] t205589 = true := by
  decide +kernel
def t205588 : CertTree := (.branch false t219151 [(1,t219152)])
theorem t205588_ok : checkTreeNode 11 72 13 [4,0,6,1,8,10,12,11,3,2] [] [] t205588 = true := by
  dsimp only [t205588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219151_ok,t219152_ok]
  decide +kernel
def t205587 : CertTree := (.conflictDup 0 2 7 10)
theorem t205587_ok : checkTreeNode 11 72 13 [4,12,6,1,8,10,0,11,3,2] [] [] t205587 = true := by
  decide +kernel
def t205586 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t205586_ok : checkTreeNode 11 72 13 [4,0,6,1,8,10,0,11,3,2] [12] [] t205586 = true := by
  decide +kernel
def t180680 : CertTree := (.branch false t205619 [(2,t205620),(5,t205621)])
theorem t180680_ok : checkTreeNode 11 72 12 [4,10,0,1,6,0,9,8,3,2] [] [] t180680 = true := by
  dsimp only [t180680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205619_ok,t205620_ok,t205621_ok]
  decide +kernel
def t180679 : CertTree := (.conflictDup 3 6 7 10)
theorem t180679_ok : checkTreeNode 11 72 12 [4,10,0,1,6,9,8,11,3,2] [] [] t180679 = true := by
  decide +kernel
def t180678 : CertTree := (.advance 2 4 t205618)
theorem t180678_ok : checkTreeNode 11 72 12 [4,10,11,1,6,9,8,0,3,2] [] [] t180678 = true := by
  dsimp only [t180678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205618_ok]
  decide +kernel
def t180677 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180677_ok : checkTreeNode 11 72 12 [4,10,0,1,6,9,8,0,3,2] [11] [] t180677 = true := by
  decide +kernel
def t180676 : CertTree := (.conflictDup 2 5 7 10)
theorem t180676_ok : checkTreeNode 11 72 12 [4,0,9,1,6,0,8,11,3,2] [] [] t180676 = true := by
  decide +kernel
def t180675 : CertTree := (.branch false t205615 [(1,t205616),(7,t205617)])
theorem t180675_ok : checkTreeNode 11 72 12 [4,0,9,1,6,11,8,0,3,2] [] [] t180675 = true := by
  dsimp only [t180675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205615_ok,t205616_ok,t205617_ok]
  decide +kernel
def t180674 : CertTree := (.branch false t205612 [(5,t205613),(7,t205614)])
theorem t180674_ok : checkTreeNode 11 72 12 [4,11,9,1,6,0,8,0,3,2] [] [] t180674 = true := by
  dsimp only [t180674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205612_ok,t205613_ok,t205614_ok]
  decide +kernel
def t180673 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180673_ok : checkTreeNode 11 72 12 [4,0,9,1,6,0,8,0,3,2] [11] [] t180673 = true := by
  decide +kernel
def t180672 : CertTree := (.conflictDup 4 6 7 10)
theorem t180672_ok : checkTreeNode 11 72 12 [4,9,0,1,6,10,8,11,3,2] [] [] t180672 = true := by
  decide +kernel
def t180671 : CertTree := (.conflictDup 2 5 5 7)
theorem t180671_ok : checkTreeNode 11 72 12 [4,9,11,1,6,10,8,0,3,2] [] [] t180671 = true := by
  decide +kernel
def t180670 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180670_ok : checkTreeNode 11 72 12 [4,9,0,1,6,10,8,0,3,2] [11] [] t180670 = true := by
  decide +kernel
def t180669 : CertTree := (.branch false t205609 [(5,t205610),(7,t205611)])
theorem t180669_ok : checkTreeNode 11 72 12 [4,9,10,1,6,0,8,0,3,2] [] [] t180669 = true := by
  dsimp only [t180669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205609_ok,t205610_ok,t205611_ok]
  decide +kernel
def t180668 : CertTree := (.conflictDup 4 6 7 9)
theorem t180668_ok : checkTreeNode 11 72 12 [4,9,0,1,6,8,10,11,3,2] [] [] t180668 = true := by
  decide +kernel
def t180667 : CertTree := (.conflictDup 2 5 5 7)
theorem t180667_ok : checkTreeNode 11 72 12 [4,9,11,1,6,8,10,0,3,2] [] [] t180667 = true := by
  decide +kernel
def t180666 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180666_ok : checkTreeNode 11 72 12 [4,9,0,1,6,8,10,0,3,2] [11] [] t180666 = true := by
  decide +kernel
def t180665 : CertTree := (.branch false t205606 [(1,t205607),(5,t205608)])
theorem t180665_ok : checkTreeNode 11 72 12 [4,0,8,1,6,0,10,11,3,2] [] [] t180665 = true := by
  dsimp only [t180665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205606_ok,t205607_ok,t205608_ok]
  decide +kernel
def t180664 : CertTree := (.dual 7 [(1,p 0x152907162082)] [])
theorem t180664_ok : checkTreeNode 11 72 12 [4,0,8,1,6,11,10,0,3,2] [] [] t180664 = true := by
  decide +kernel
def t180663 : CertTree := (.conflictDup 0 2 2 5)
theorem t180663_ok : checkTreeNode 11 72 12 [4,11,8,1,6,0,10,0,3,2] [] [] t180663 = true := by
  decide +kernel
def t180662 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180662_ok : checkTreeNode 11 72 12 [4,0,8,1,6,0,10,0,3,2] [11] [] t180662 = true := by
  decide +kernel
def t180661 : CertTree := (.advance 0 2 t205605)
theorem t180661_ok : checkTreeNode 11 72 12 [4,8,0,1,6,11,9,10,3,2] [] [] t180661 = true := by
  dsimp only [t180661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205605_ok]
  decide +kernel
def t180660 : CertTree := (.conflictDup 0 4 6 10)
theorem t180660_ok : checkTreeNode 11 72 12 [4,8,11,1,6,0,9,10,3,2] [] [] t180660 = true := by
  decide +kernel
def t180659 : CertTree := (.dual 1 [(1,p 0x63182106)] [])
theorem t180659_ok : checkTreeNode 11 72 12 [4,8,0,1,6,0,9,10,3,2] [11] [] t180659 = true := by
  decide +kernel
def t180658 : CertTree := (.conflictDup 4 6 7 10)
theorem t180658_ok : checkTreeNode 11 72 12 [4,8,0,1,6,10,9,11,3,2] [] [] t180658 = true := by
  decide +kernel
def t180657 : CertTree := (.conflictDup 1 3 5 7)
theorem t180657_ok : checkTreeNode 11 72 12 [4,8,11,1,6,10,9,0,3,2] [] [] t180657 = true := by
  decide +kernel
def t180656 : CertTree := (.dual 9997 [(141,p 0x15290714830a41452083c718838c2),(422,p 0x15290714830a41452083c718830c2),(141,p 0x15290714830841442083c718830c2)] [])
theorem t180656_ok : checkTreeNode 11 72 12 [4,8,0,1,6,10,9,0,3,2] [11] [] t180656 = true := by
  decide +kernel
def t180655 : CertTree := (.conflictDup 3 6 7 10)
theorem t180655_ok : checkTreeNode 11 72 12 [4,8,0,1,6,9,10,11,3,2] [] [] t180655 = true := by
  decide +kernel
def t180654 : CertTree := (.conflictDup 1 3 5 7)
theorem t180654_ok : checkTreeNode 11 72 12 [4,8,11,1,6,9,10,0,3,2] [] [] t180654 = true := by
  decide +kernel
def t180653 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180653_ok : checkTreeNode 11 72 12 [4,8,0,1,6,9,10,0,3,2] [11] [] t180653 = true := by
  decide +kernel
def t180652 : CertTree := (.branch false t205602 [(1,t205603),(4,t205604)])
theorem t180652_ok : checkTreeNode 11 72 12 [4,0,6,1,0,10,9,8,3,2] [] [] t180652 = true := by
  dsimp only [t180652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205602_ok,t205603_ok,t205604_ok]
  decide +kernel
def t180651 : CertTree := (.branch false t205599 [(1,t205600),(4,t205601)])
theorem t180651_ok : checkTreeNode 11 72 12 [4,0,6,1,0,9,10,8,3,2] [] [] t180651 = true := by
  dsimp only [t180651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205599_ok,t205600_ok,t205601_ok]
  decide +kernel
def t180650 : CertTree := (.conflictDup 3 5 7 9)
theorem t180650_ok : checkTreeNode 11 72 12 [4,0,6,1,11,10,8,9,3,2] [] [] t180650 = true := by
  decide +kernel
def t180649 : CertTree := (.conflictDup 0 4 6 10)
theorem t180649_ok : checkTreeNode 11 72 12 [4,11,6,1,0,10,8,9,3,2] [] [] t180649 = true := by
  decide +kernel
def t180648 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180648_ok : checkTreeNode 11 72 12 [4,0,6,1,0,10,8,9,3,2] [11] [] t180648 = true := by
  decide +kernel
def t180647 : CertTree := (.conflictDup 3 6 6 9)
theorem t180647_ok : checkTreeNode 11 72 12 [4,0,6,1,11,9,8,10,3,2] [] [] t180647 = true := by
  decide +kernel
def t180646 : CertTree := (.conflictDup 0 2 7 10)
theorem t180646_ok : checkTreeNode 11 72 12 [4,11,6,1,0,9,8,10,3,2] [] [] t180646 = true := by
  decide +kernel
def t180645 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180645_ok : checkTreeNode 11 72 12 [4,0,6,1,0,9,8,10,3,2] [11] [] t180645 = true := by
  decide +kernel
def t180644 : CertTree := (.conflictDup 2 5 7 10)
theorem t180644_ok : checkTreeNode 11 72 12 [4,0,6,1,9,0,8,11,3,2] [] [] t180644 = true := by
  decide +kernel
def t180643 : CertTree := (.branch false t205596 [(1,t205597),(7,t205598)])
theorem t180643_ok : checkTreeNode 11 72 12 [4,0,6,1,9,11,8,0,3,2] [] [] t180643 = true := by
  dsimp only [t180643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205596_ok,t205597_ok,t205598_ok]
  decide +kernel
def t180642 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t180642_ok : checkTreeNode 11 72 12 [4,11,6,1,9,0,8,0,3,2] [] [] t180642 = true := by
  decide +kernel
def t180641 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180641_ok : checkTreeNode 11 72 12 [4,0,6,1,9,0,8,0,3,2] [11] [] t180641 = true := by
  decide +kernel
def t180640 : CertTree := (.conflictDup 1 4 7 10)
theorem t180640_ok : checkTreeNode 11 72 12 [4,9,6,1,0,10,8,11,3,2] [] [] t180640 = true := by
  decide +kernel
def t180639 : CertTree := (.conflictDup 2 5 5 7)
theorem t180639_ok : checkTreeNode 11 72 12 [4,9,6,1,11,10,8,0,3,2] [] [] t180639 = true := by
  decide +kernel
def t180638 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180638_ok : checkTreeNode 11 72 12 [4,9,6,1,0,10,8,0,3,2] [11] [] t180638 = true := by
  decide +kernel
def t180637 : CertTree := (.conflictDup 3 5 7 9)
theorem t180637_ok : checkTreeNode 11 72 12 [4,0,6,1,11,8,10,9,3,2] [] [] t180637 = true := by
  decide +kernel
def t180636 : CertTree := (.conflictDup 0 4 6 9)
theorem t180636_ok : checkTreeNode 11 72 12 [4,11,6,1,0,8,10,9,3,2] [] [] t180636 = true := by
  decide +kernel
def t180635 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180635_ok : checkTreeNode 11 72 12 [4,0,6,1,0,8,10,9,3,2] [11] [] t180635 = true := by
  decide +kernel
def t180634 : CertTree := (.advance 7 9 t205595)
theorem t180634_ok : checkTreeNode 11 72 12 [4,0,6,1,10,8,0,9,3,2] [] [] t180634 = true := by
  dsimp only [t180634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205595_ok]
  decide +kernel
def t180633 : CertTree := (.conflictDup 4 6 6 8)
theorem t180633_ok : checkTreeNode 11 72 12 [4,0,6,1,11,8,9,10,3,2] [] [] t180633 = true := by
  decide +kernel
def t180632 : CertTree := (.conflictDup 0 2 7 10)
theorem t180632_ok : checkTreeNode 11 72 12 [4,11,6,1,0,8,9,10,3,2] [] [] t180632 = true := by
  decide +kernel
def t180631 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180631_ok : checkTreeNode 11 72 12 [4,0,6,1,0,8,9,10,3,2] [11] [] t180631 = true := by
  decide +kernel
def t180630 : CertTree := (.conflictDup 2 5 7 10)
theorem t180630_ok : checkTreeNode 11 72 12 [4,0,6,1,9,8,0,11,3,2] [] [] t180630 = true := by
  decide +kernel
def t180629 : CertTree := (.branch false t205592 [(1,t205593),(7,t205594)])
theorem t180629_ok : checkTreeNode 11 72 12 [4,0,6,1,9,8,11,0,3,2] [] [] t180629 = true := by
  dsimp only [t180629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205592_ok,t205593_ok,t205594_ok]
  decide +kernel
def t180628 : CertTree := (.conflictDup 1 3 4 6)
theorem t180628_ok : checkTreeNode 11 72 12 [4,11,6,1,9,8,0,0,3,2] [] [] t180628 = true := by
  decide +kernel
def t180627 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t180627_ok : checkTreeNode 11 72 12 [4,0,6,1,9,8,0,0,3,2] [11] [] t180627 = true := by
  decide +kernel
def t180626 : CertTree := (.conflictDup 1 4 7 10)
theorem t180626_ok : checkTreeNode 11 72 12 [4,9,6,1,0,8,10,11,3,2] [] [] t180626 = true := by
  decide +kernel
def t180625 : CertTree := (.conflictDup 2 5 5 7)
theorem t180625_ok : checkTreeNode 11 72 12 [4,9,6,1,11,8,10,0,3,2] [] [] t180625 = true := by
  decide +kernel
def t180624 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180624_ok : checkTreeNode 11 72 12 [4,9,6,1,0,8,10,0,3,2] [11] [] t180624 = true := by
  decide +kernel
def t180623 : CertTree := (.branch false t205589 [(1,t205590),(5,t205591)])
theorem t180623_ok : checkTreeNode 11 72 12 [4,0,6,1,8,0,10,11,3,2] [] [] t180623 = true := by
  dsimp only [t180623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205589_ok,t205590_ok,t205591_ok]
  decide +kernel
def t180622 : CertTree := (.dual 7 [(1,p 0x152907162082)] [])
theorem t180622_ok : checkTreeNode 11 72 12 [4,0,6,1,8,11,10,0,3,2] [] [] t180622 = true := by
  decide +kernel
def t180621 : CertTree := (.conflictDup 0 2 2 5)
theorem t180621_ok : checkTreeNode 11 72 12 [4,11,6,1,8,0,10,0,3,2] [] [] t180621 = true := by
  decide +kernel
def t180620 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180620_ok : checkTreeNode 11 72 12 [4,0,6,1,8,0,10,0,3,2] [11] [] t180620 = true := by
  decide +kernel
def t180619 : CertTree := (.branch false t205586 [(1,t205587),(6,t205588)])
theorem t180619_ok : checkTreeNode 11 72 12 [4,0,6,1,8,10,0,11,3,2] [] [] t180619 = true := by
  dsimp only [t180619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205586_ok,t205587_ok,t205588_ok]
  decide +kernel
def t180618 : CertTree := (.dual 7 [(1,p 0x152907162082)] [])
theorem t180618_ok : checkTreeNode 11 72 12 [4,0,6,1,8,10,11,0,3,2] [] [] t180618 = true := by
  decide +kernel
def t180617 : CertTree := (.conflictDup 1 4 4 6)
theorem t180617_ok : checkTreeNode 11 72 12 [4,11,6,1,8,10,0,0,3,2] [] [] t180617 = true := by
  decide +kernel
def t180616 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t180616_ok : checkTreeNode 11 72 12 [4,0,6,1,8,10,0,0,3,2] [11] [] t180616 = true := by
  decide +kernel
def t147022 : CertTree := (.conflictDup 3 6 6 8)
theorem t147022_ok : checkTreeNode 11 72 11 [4,0,0,1,6,10,9,8,3,2] [] [] t147022 = true := by
  decide +kernel
def t147021 : CertTree := (.conflictDup 2 4 7 9)
theorem t147021_ok : checkTreeNode 11 72 11 [4,0,10,1,6,0,9,8,3,2] [] [] t147021 = true := by
  decide +kernel
def t147020 : CertTree := (.advance 7 9 t180680)
theorem t147020_ok : checkTreeNode 11 72 11 [4,10,0,1,6,0,9,8,3,2] [] [] t147020 = true := by
  dsimp only [t147020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180680_ok]
  decide +kernel
def t147019 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147019_ok : checkTreeNode 11 72 11 [4,0,0,1,6,0,9,8,3,2] [10] [] t147019 = true := by
  decide +kernel
def t147018 : CertTree := (.conflictDup 3 6 6 8)
theorem t147018_ok : checkTreeNode 11 72 11 [4,0,0,1,6,10,8,9,3,2] [] [] t147018 = true := by
  decide +kernel
def t147017 : CertTree := (.conflictDup 2 5 6 8)
theorem t147017_ok : checkTreeNode 11 72 11 [4,0,10,1,6,0,8,9,3,2] [] [] t147017 = true := by
  decide +kernel
def t147016 : CertTree := (.conflictDup 0 2 7 10)
theorem t147016_ok : checkTreeNode 11 72 11 [4,10,0,1,6,0,8,9,3,2] [] [] t147016 = true := by
  decide +kernel
def t147015 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147015_ok : checkTreeNode 11 72 11 [4,0,0,1,6,0,8,9,3,2] [10] [] t147015 = true := by
  decide +kernel
def t147014 : CertTree := (.conflictDup 4 6 7 10)
theorem t147014_ok : checkTreeNode 11 72 11 [4,0,0,1,6,9,8,10,3,2] [] [] t147014 = true := by
  decide +kernel
def t147013 : CertTree := (.conflictDup 2 5 5 7)
theorem t147013_ok : checkTreeNode 11 72 11 [4,0,10,1,6,9,8,0,3,2] [] [] t147013 = true := by
  decide +kernel
def t147012 : CertTree := (.branch false t180677 [(2,t180678),(7,t180679)])
theorem t147012_ok : checkTreeNode 11 72 11 [4,10,0,1,6,9,8,0,3,2] [] [] t147012 = true := by
  dsimp only [t147012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180677_ok,t180678_ok,t180679_ok]
  decide +kernel
def t147011 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t147011_ok : checkTreeNode 11 72 11 [4,0,0,1,6,9,8,0,3,2] [10] [] t147011 = true := by
  decide +kernel
def t147010 : CertTree := (.branch false t180673 [(1,t180674),(5,t180675),(7,t180676)])
theorem t147010_ok : checkTreeNode 11 72 11 [4,0,9,1,6,0,8,0,3,2] [] [] t147010 = true := by
  dsimp only [t147010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180673_ok,t180674_ok,t180675_ok,t180676_ok]
  decide +kernel
def t147009 : CertTree := (.conflictDup 0 2 7 9)
theorem t147009_ok : checkTreeNode 11 72 11 [4,9,0,1,6,0,8,10,3,2] [] [] t147009 = true := by
  decide +kernel
def t147008 : CertTree := (.branch false t180670 [(2,t180671),(7,t180672)])
theorem t147008_ok : checkTreeNode 11 72 11 [4,9,0,1,6,10,8,0,3,2] [] [] t147008 = true := by
  dsimp only [t147008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180670_ok,t180671_ok,t180672_ok]
  decide +kernel
def t147007 : CertTree := (.advance 2 4 t180669)
theorem t147007_ok : checkTreeNode 11 72 11 [4,9,10,1,6,0,8,0,3,2] [] [] t147007 = true := by
  dsimp only [t147007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180669_ok]
  decide +kernel
def t147006 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147006_ok : checkTreeNode 11 72 11 [4,9,0,1,6,0,8,0,3,2] [10] [] t147006 = true := by
  decide +kernel
def t147005 : CertTree := (.conflictDup 3 6 7 10)
theorem t147005_ok : checkTreeNode 11 72 11 [4,0,0,1,6,8,9,10,3,2] [] [] t147005 = true := by
  decide +kernel
def t147004 : CertTree := (.conflictDup 2 5 5 7)
theorem t147004_ok : checkTreeNode 11 72 11 [4,0,10,1,6,8,9,0,3,2] [] [] t147004 = true := by
  decide +kernel
def t147003 : CertTree := (.conflictDup 0 2 4 6)
theorem t147003_ok : checkTreeNode 11 72 11 [4,10,0,1,6,8,9,0,3,2] [] [] t147003 = true := by
  decide +kernel
def t147002 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t147002_ok : checkTreeNode 11 72 11 [4,0,0,1,6,8,9,0,3,2] [10] [] t147002 = true := by
  decide +kernel
def t147001 : CertTree := (.conflictDup 3 6 7 10)
theorem t147001_ok : checkTreeNode 11 72 11 [4,9,0,1,6,8,0,10,3,2] [] [] t147001 = true := by
  decide +kernel
def t147000 : CertTree := (.branch false t180666 [(2,t180667),(7,t180668)])
theorem t147000_ok : checkTreeNode 11 72 11 [4,9,0,1,6,8,10,0,3,2] [] [] t147000 = true := by
  dsimp only [t147000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180666_ok,t180667_ok,t180668_ok]
  decide +kernel
def t146999 : CertTree := (.dual 16 [(2,p 0x2aa8e730739439c8),(1,p 0x2a39ce),(1,p 0x2239ce)] [])
theorem t146999_ok : checkTreeNode 11 72 11 [4,9,10,1,6,8,0,0,3,2] [] [] t146999 = true := by
  decide +kernel
def t146998 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t146998_ok : checkTreeNode 11 72 11 [4,9,0,1,6,8,0,0,3,2] [10] [] t146998 = true := by
  decide +kernel
def t146997 : CertTree := (.conflictDup 2 5 7 10)
theorem t146997_ok : checkTreeNode 11 72 11 [4,0,8,1,6,0,0,10,3,2] [] [] t146997 = true := by
  decide +kernel
def t146996 : CertTree := (.branch false t180662 [(1,t180663),(5,t180664),(7,t180665)])
theorem t146996_ok : checkTreeNode 11 72 11 [4,0,8,1,6,0,10,0,3,2] [] [] t146996 = true := by
  dsimp only [t146996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180662_ok,t180663_ok,t180664_ok,t180665_ok]
  decide +kernel
def t146995 : CertTree := (.dual 16 [(2,p 0x1554739839ca1ce4162082),(1,p 0x151ce70a1082),(1,p 0x2239ce)] [])
theorem t146995_ok : checkTreeNode 11 72 11 [4,0,8,1,6,10,0,0,3,2] [] [] t146995 = true := by
  decide +kernel
def t146994 : CertTree := (.dual 7 [(1,p 0xaaa78e62873103186)] [])
theorem t146994_ok : checkTreeNode 11 72 11 [4,10,8,1,6,0,0,0,3,2] [] [] t146994 = true := by
  decide +kernel
def t146993 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t146993_ok : checkTreeNode 11 72 11 [4,0,8,1,6,0,0,0,3,2] [10] [] t146993 = true := by
  decide +kernel
def t146992 : CertTree := (.branch false t180659 [(2,t180660),(5,t180661)])
theorem t146992_ok : checkTreeNode 11 72 11 [4,8,0,1,6,0,9,10,3,2] [] [] t146992 = true := by
  dsimp only [t146992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180659_ok,t180660_ok,t180661_ok]
  decide +kernel
def t146991 : CertTree := (.branch false t180656 [(2,t180657),(7,t180658)])
theorem t146991_ok : checkTreeNode 11 72 11 [4,8,0,1,6,10,9,0,3,2] [] [] t146991 = true := by
  dsimp only [t146991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180656_ok,t180657_ok,t180658_ok]
  decide +kernel
def t146990 : CertTree := (.dual 11 [(1,p 0x54a41c78e62873103186),(1,p 0x2a4a0e3c63143188)] [])
theorem t146990_ok : checkTreeNode 11 72 11 [4,8,10,1,6,0,9,0,3,2] [] [] t146990 = true := by
  decide +kernel
def t146989 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146989_ok : checkTreeNode 11 72 11 [4,8,0,1,6,0,9,0,3,2] [10] [] t146989 = true := by
  decide +kernel
def t146988 : CertTree := (.conflictDup 4 6 7 10)
theorem t146988_ok : checkTreeNode 11 72 11 [4,8,0,1,6,9,0,10,3,2] [] [] t146988 = true := by
  decide +kernel
def t146987 : CertTree := (.branch false t180653 [(2,t180654),(7,t180655)])
theorem t146987_ok : checkTreeNode 11 72 11 [4,8,0,1,6,9,10,0,3,2] [] [] t146987 = true := by
  dsimp only [t146987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180653_ok,t180654_ok,t180655_ok]
  decide +kernel
def t146986 : CertTree := (.dual 10000 [(1111,p 0x2aa8e730739439c8),(556,p 0x2a39ce),(1666,p 0x2239ce)] [])
theorem t146986_ok : checkTreeNode 11 72 11 [4,8,10,1,6,9,0,0,3,2] [] [] t146986 = true := by
  decide +kernel
def t146985 : CertTree := (.dual 8 [(1,p 0x1544739839ca2c518820c2),(4,p 0x2239ce)] [])
theorem t146985_ok : checkTreeNode 11 72 11 [4,8,0,1,6,9,0,0,3,2] [10] [] t146985 = true := by
  decide +kernel
def t146984 : CertTree := (.advance 7 9 t180652)
theorem t146984_ok : checkTreeNode 11 72 11 [4,0,6,1,0,10,9,8,3,2] [] [] t146984 = true := by
  dsimp only [t146984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180652_ok]
  decide +kernel
def t146983 : CertTree := (.conflictDup 3 5 7 9)
theorem t146983_ok : checkTreeNode 11 72 11 [4,0,6,1,10,0,9,8,3,2] [] [] t146983 = true := by
  decide +kernel
def t146982 : CertTree := (.conflictDup 0 3 6 9)
theorem t146982_ok : checkTreeNode 11 72 11 [4,10,6,1,0,0,9,8,3,2] [] [] t146982 = true := by
  decide +kernel
def t146981 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t146981_ok : checkTreeNode 11 72 11 [4,0,6,1,0,0,9,8,3,2] [10] [] t146981 = true := by
  decide +kernel
def t146980 : CertTree := (.advance 7 9 t180651)
theorem t146980_ok : checkTreeNode 11 72 11 [4,0,6,1,0,9,10,8,3,2] [] [] t146980 = true := by
  dsimp only [t146980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180651_ok]
  decide +kernel
def t146979 : CertTree := (.conflictDup 3 5 7 9)
theorem t146979_ok : checkTreeNode 11 72 11 [4,0,6,1,10,9,0,8,3,2] [] [] t146979 = true := by
  decide +kernel
def t146978 : CertTree := (.dual 5 [(1,p 0x2a39cc3462902946)] [])
theorem t146978_ok : checkTreeNode 11 72 11 [4,10,6,1,0,9,0,8,3,2] [] [] t146978 = true := by
  decide +kernel
def t146977 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146977_ok : checkTreeNode 11 72 11 [4,0,6,1,0,9,0,8,3,2] [10] [] t146977 = true := by
  decide +kernel
def t146976 : CertTree := (.branch false t180648 [(1,t180649),(4,t180650)])
theorem t146976_ok : checkTreeNode 11 72 11 [4,0,6,1,0,10,8,9,3,2] [] [] t146976 = true := by
  dsimp only [t146976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180648_ok,t180649_ok,t180650_ok]
  decide +kernel
def t146975 : CertTree := (.conflictDup 2 5 6 8)
theorem t146975_ok : checkTreeNode 11 72 11 [4,0,6,1,10,0,8,9,3,2] [] [] t146975 = true := by
  decide +kernel
def t146974 : CertTree := (.conflictDup 0 2 7 10)
theorem t146974_ok : checkTreeNode 11 72 11 [4,10,6,1,0,0,8,9,3,2] [] [] t146974 = true := by
  decide +kernel
def t146973 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t146973_ok : checkTreeNode 11 72 11 [4,0,6,1,0,0,8,9,3,2] [10] [] t146973 = true := by
  decide +kernel
def t146972 : CertTree := (.branch false t180645 [(1,t180646),(4,t180647)])
theorem t146972_ok : checkTreeNode 11 72 11 [4,0,6,1,0,9,8,10,3,2] [] [] t146972 = true := by
  dsimp only [t146972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180645_ok,t180646_ok,t180647_ok]
  decide +kernel
def t146971 : CertTree := (.conflictDup 2 5 5 7)
theorem t146971_ok : checkTreeNode 11 72 11 [4,0,6,1,10,9,8,0,3,2] [] [] t146971 = true := by
  decide +kernel
def t146970 : CertTree := (.conflictDup 1 4 5 7)
theorem t146970_ok : checkTreeNode 11 72 11 [4,10,6,1,0,9,8,0,3,2] [] [] t146970 = true := by
  decide +kernel
def t146969 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146969_ok : checkTreeNode 11 72 11 [4,0,6,1,0,9,8,0,3,2] [10] [] t146969 = true := by
  decide +kernel
def t146968 : CertTree := (.branch false t180641 [(1,t180642),(5,t180643),(7,t180644)])
theorem t146968_ok : checkTreeNode 11 72 11 [4,0,6,1,9,0,8,0,3,2] [] [] t146968 = true := by
  dsimp only [t146968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180641_ok,t180642_ok,t180643_ok,t180644_ok]
  decide +kernel
def t146967 : CertTree := (.conflictDup 1 3 7 10)
theorem t146967_ok : checkTreeNode 11 72 11 [4,9,6,1,0,0,8,10,3,2] [] [] t146967 = true := by
  decide +kernel
def t146966 : CertTree := (.branch false t180638 [(4,t180639),(7,t180640)])
theorem t146966_ok : checkTreeNode 11 72 11 [4,9,6,1,0,10,8,0,3,2] [] [] t146966 = true := by
  dsimp only [t146966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180638_ok,t180639_ok,t180640_ok]
  decide +kernel
def t146965 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t146965_ok : checkTreeNode 11 72 11 [4,9,6,1,10,0,8,0,3,2] [] [] t146965 = true := by
  decide +kernel
def t146964 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t146964_ok : checkTreeNode 11 72 11 [4,9,6,1,0,0,8,0,3,2] [10] [] t146964 = true := by
  decide +kernel
def t146963 : CertTree := (.branch false t180635 [(1,t180636),(4,t180637)])
theorem t146963_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,10,9,3,2] [] [] t146963 = true := by
  dsimp only [t146963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180635_ok,t180636_ok,t180637_ok]
  decide +kernel
def t146962 : CertTree := (.advance 3 5 t180634)
theorem t146962_ok : checkTreeNode 11 72 11 [4,0,6,1,10,8,0,9,3,2] [] [] t146962 = true := by
  dsimp only [t146962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180634_ok]
  decide +kernel
def t146961 : CertTree := (.conflictDup 0 2 7 10)
theorem t146961_ok : checkTreeNode 11 72 11 [4,10,6,1,0,8,0,9,3,2] [] [] t146961 = true := by
  decide +kernel
def t146960 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146960_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,0,9,3,2] [10] [] t146960 = true := by
  decide +kernel
def t146959 : CertTree := (.branch false t180631 [(1,t180632),(4,t180633)])
theorem t146959_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,9,10,3,2] [] [] t146959 = true := by
  dsimp only [t146959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180631_ok,t180632_ok,t180633_ok]
  decide +kernel
def t146958 : CertTree := (.conflictDup 2 5 5 7)
theorem t146958_ok : checkTreeNode 11 72 11 [4,0,6,1,10,8,9,0,3,2] [] [] t146958 = true := by
  decide +kernel
def t146957 : CertTree := (.conflictDup 1 4 5 7)
theorem t146957_ok : checkTreeNode 11 72 11 [4,10,6,1,0,8,9,0,3,2] [] [] t146957 = true := by
  decide +kernel
def t146956 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146956_ok : checkTreeNode 11 72 11 [4,0,6,1,0,8,9,0,3,2] [10] [] t146956 = true := by
  decide +kernel
def t146955 : CertTree := (.branch false t180627 [(1,t180628),(6,t180629),(7,t180630)])
theorem t146955_ok : checkTreeNode 11 72 11 [4,0,6,1,9,8,0,0,3,2] [] [] t146955 = true := by
  dsimp only [t146955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180627_ok,t180628_ok,t180629_ok,t180630_ok]
  decide +kernel
def t146954 : CertTree := (.conflictDup 1 3 7 10)
theorem t146954_ok : checkTreeNode 11 72 11 [4,9,6,1,0,8,0,10,3,2] [] [] t146954 = true := by
  decide +kernel
def t146953 : CertTree := (.branch false t180624 [(4,t180625),(7,t180626)])
theorem t146953_ok : checkTreeNode 11 72 11 [4,9,6,1,0,8,10,0,3,2] [] [] t146953 = true := by
  dsimp only [t146953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180624_ok,t180625_ok,t180626_ok]
  decide +kernel
def t146952 : CertTree := (.conflictDup 0 3 3 6)
theorem t146952_ok : checkTreeNode 11 72 11 [4,9,6,1,10,8,0,0,3,2] [] [] t146952 = true := by
  decide +kernel
def t146951 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146951_ok : checkTreeNode 11 72 11 [4,9,6,1,0,8,0,0,3,2] [10] [] t146951 = true := by
  decide +kernel
def t146950 : CertTree := (.conflictDup 2 5 7 10)
theorem t146950_ok : checkTreeNode 11 72 11 [4,0,6,1,8,0,0,10,3,2] [] [] t146950 = true := by
  decide +kernel
def t146949 : CertTree := (.branch false t180620 [(1,t180621),(5,t180622),(7,t180623)])
theorem t146949_ok : checkTreeNode 11 72 11 [4,0,6,1,8,0,10,0,3,2] [] [] t146949 = true := by
  dsimp only [t146949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180620_ok,t180621_ok,t180622_ok,t180623_ok]
  decide +kernel
def t146948 : CertTree := (.branch false t180616 [(1,t180617),(6,t180618),(7,t180619)])
theorem t146948_ok : checkTreeNode 11 72 11 [4,0,6,1,8,10,0,0,3,2] [] [] t146948 = true := by
  dsimp only [t146948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180616_ok,t180617_ok,t180618_ok,t180619_ok]
  decide +kernel
def t146947 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t146947_ok : checkTreeNode 11 72 11 [4,10,6,1,8,0,0,0,3,2] [] [] t146947 = true := by
  decide +kernel
def t146946 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t146946_ok : checkTreeNode 11 72 11 [4,0,6,1,8,0,0,0,3,2] [10] [] t146946 = true := by
  decide +kernel
def t107770 : CertTree := (.branch false t147019 [(1,t147020),(2,t147021),(5,t147022)])
theorem t107770_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,9,8,3,2] [] [] t107770 = true := by
  dsimp only [t107770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147019_ok,t147020_ok,t147021_ok,t147022_ok]
  decide +kernel
def t107769 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t107769_ok : checkTreeNode 11 72 10 [4,0,0,1,6,9,0,8,3,2] [] [] t107769 = true := by
  decide +kernel
def t107768 : CertTree := (.dual 2 [(1,p 0xf18c60a1082),(1,p 0x1e318c)] [])
theorem t107768_ok : checkTreeNode 11 72 10 [4,0,9,1,6,0,0,8,3,2] [] [] t107768 = true := by
  decide +kernel
def t107767 : CertTree := (.conflictDup 0 2 7 10)
theorem t107767_ok : checkTreeNode 11 72 10 [4,9,0,1,6,0,0,8,3,2] [] [] t107767 = true := by
  decide +kernel
def t107766 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t107766_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,0,8,3,2] [9] [] t107766 = true := by
  decide +kernel
def t107765 : CertTree := (.branch false t147015 [(1,t147016),(2,t147017),(5,t147018)])
theorem t107765_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,8,9,3,2] [] [] t107765 = true := by
  dsimp only [t107765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147015_ok,t147016_ok,t147017_ok,t147018_ok]
  decide +kernel
def t107764 : CertTree := (.branch false t147011 [(1,t147012),(2,t147013),(7,t147014)])
theorem t107764_ok : checkTreeNode 11 72 10 [4,0,0,1,6,9,8,0,3,2] [] [] t107764 = true := by
  dsimp only [t107764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147011_ok,t147012_ok,t147013_ok,t147014_ok]
  decide +kernel
def t107763 : CertTree := (.advance 2 4 t147010)
theorem t107763_ok : checkTreeNode 11 72 10 [4,0,9,1,6,0,8,0,3,2] [] [] t107763 = true := by
  dsimp only [t107763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147010_ok]
  decide +kernel
def t107762 : CertTree := (.branch false t147006 [(2,t147007),(5,t147008),(7,t147009)])
theorem t107762_ok : checkTreeNode 11 72 10 [4,9,0,1,6,0,8,0,3,2] [] [] t107762 = true := by
  dsimp only [t107762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147006_ok,t147007_ok,t147008_ok,t147009_ok]
  decide +kernel
def t107761 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t107761_ok : checkTreeNode 11 72 10 [4,0,0,1,6,0,8,0,3,2] [9] [] t107761 = true := by
  decide +kernel
def t107760 : CertTree := (.conflictDup 4 6 7 10)
theorem t107760_ok : checkTreeNode 11 72 10 [4,0,0,1,6,8,0,9,3,2] [] [] t107760 = true := by
  decide +kernel
def t107759 : CertTree := (.branch false t147002 [(1,t147003),(2,t147004),(7,t147005)])
theorem t107759_ok : checkTreeNode 11 72 10 [4,0,0,1,6,8,9,0,3,2] [] [] t107759 = true := by
  dsimp only [t107759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147002_ok,t147003_ok,t147004_ok,t147005_ok]
  decide +kernel
def t107758 : CertTree := (.dual 9 [(1,p 0x1554739839ca1ce4162082),(1,p 0x54f1ce60a1082)] [])
theorem t107758_ok : checkTreeNode 11 72 10 [4,0,9,1,6,8,0,0,3,2] [] [] t107758 = true := by
  decide +kernel
def t107757 : CertTree := (.branch false t146998 [(2,t146999),(6,t147000),(7,t147001)])
theorem t107757_ok : checkTreeNode 11 72 10 [4,9,0,1,6,8,0,0,3,2] [] [] t107757 = true := by
  dsimp only [t107757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146998_ok,t146999_ok,t147000_ok,t147001_ok]
  decide +kernel
def t107756 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t107756_ok : checkTreeNode 11 72 10 [4,0,0,1,6,8,0,0,3,2] [9] [] t107756 = true := by
  decide +kernel
def t107755 : CertTree := (.branch false t146993 [(1,t146994),(5,t146995),(6,t146996),(7,t146997)])
theorem t107755_ok : checkTreeNode 11 72 10 [4,0,8,1,6,0,0,0,3,2] [] [] t107755 = true := by
  dsimp only [t107755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146993_ok,t146994_ok,t146995_ok,t146996_ok,t146997_ok]
  decide +kernel
def t107754 : CertTree := (.conflictDup 0 2 7 9)
theorem t107754_ok : checkTreeNode 11 72 10 [4,8,0,1,6,0,0,9,3,2] [] [] t107754 = true := by
  decide +kernel
def t107753 : CertTree := (.branch false t146989 [(2,t146990),(5,t146991),(7,t146992)])
theorem t107753_ok : checkTreeNode 11 72 10 [4,8,0,1,6,0,9,0,3,2] [] [] t107753 = true := by
  dsimp only [t107753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146989_ok,t146990_ok,t146991_ok,t146992_ok]
  decide +kernel
def t107752 : CertTree := (.branch false t146985 [(2,t146986),(6,t146987),(7,t146988)])
theorem t107752_ok : checkTreeNode 11 72 10 [4,8,0,1,6,9,0,0,3,2] [] [] t107752 = true := by
  dsimp only [t107752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146985_ok,t146986_ok,t146987_ok,t146988_ok]
  decide +kernel
def t107751 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t107751_ok : checkTreeNode 11 72 10 [4,8,9,1,6,0,0,0,3,2] [] [] t107751 = true := by
  decide +kernel
def t107750 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t107750_ok : checkTreeNode 11 72 10 [4,8,0,1,6,0,0,0,3,2] [9] [] t107750 = true := by
  decide +kernel
def t107749 : CertTree := (.branch false t146981 [(1,t146982),(4,t146983),(5,t146984)])
theorem t107749_ok : checkTreeNode 11 72 10 [4,0,6,1,0,0,9,8,3,2] [] [] t107749 = true := by
  dsimp only [t107749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146981_ok,t146982_ok,t146983_ok,t146984_ok]
  decide +kernel
def t107748 : CertTree := (.branch false t146977 [(1,t146978),(4,t146979),(6,t146980)])
theorem t107748_ok : checkTreeNode 11 72 10 [4,0,6,1,0,9,0,8,3,2] [] [] t107748 = true := by
  dsimp only [t107748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146977_ok,t146978_ok,t146979_ok,t146980_ok]
  decide +kernel
def t107747 : CertTree := (.dual 2 [(1,p 0xf18c60a1082),(1,p 0x1e318c)] [])
theorem t107747_ok : checkTreeNode 11 72 10 [4,0,6,1,9,0,0,8,3,2] [] [] t107747 = true := by
  decide +kernel
def t107746 : CertTree := (.conflictDup 0 2 7 10)
theorem t107746_ok : checkTreeNode 11 72 10 [4,9,6,1,0,0,0,8,3,2] [] [] t107746 = true := by
  decide +kernel
def t107745 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t107745_ok : checkTreeNode 11 72 10 [4,0,6,1,0,0,0,8,3,2] [9] [] t107745 = true := by
  decide +kernel
def t107744 : CertTree := (.branch false t146973 [(1,t146974),(4,t146975),(5,t146976)])
theorem t107744_ok : checkTreeNode 11 72 10 [4,0,6,1,0,0,8,9,3,2] [] [] t107744 = true := by
  dsimp only [t107744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146973_ok,t146974_ok,t146975_ok,t146976_ok]
  decide +kernel
def t107743 : CertTree := (.branch false t146969 [(1,t146970),(4,t146971),(7,t146972)])
theorem t107743_ok : checkTreeNode 11 72 10 [4,0,6,1,0,9,8,0,3,2] [] [] t107743 = true := by
  dsimp only [t107743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146969_ok,t146970_ok,t146971_ok,t146972_ok]
  decide +kernel
def t107742 : CertTree := (.advance 3 5 t146968)
theorem t107742_ok : checkTreeNode 11 72 10 [4,0,6,1,9,0,8,0,3,2] [] [] t107742 = true := by
  dsimp only [t107742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146968_ok]
  decide +kernel
def t107741 : CertTree := (.branch false t146964 [(4,t146965),(5,t146966),(7,t146967)])
theorem t107741_ok : checkTreeNode 11 72 10 [4,9,6,1,0,0,8,0,3,2] [] [] t107741 = true := by
  dsimp only [t107741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146964_ok,t146965_ok,t146966_ok,t146967_ok]
  decide +kernel
def t107740 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t107740_ok : checkTreeNode 11 72 10 [4,0,6,1,0,0,8,0,3,2] [9] [] t107740 = true := by
  decide +kernel
def t107739 : CertTree := (.branch false t146960 [(1,t146961),(4,t146962),(6,t146963)])
theorem t107739_ok : checkTreeNode 11 72 10 [4,0,6,1,0,8,0,9,3,2] [] [] t107739 = true := by
  dsimp only [t107739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146960_ok,t146961_ok,t146962_ok,t146963_ok]
  decide +kernel
def t107738 : CertTree := (.branch false t146956 [(1,t146957),(4,t146958),(7,t146959)])
theorem t107738_ok : checkTreeNode 11 72 10 [4,0,6,1,0,8,9,0,3,2] [] [] t107738 = true := by
  dsimp only [t107738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146956_ok,t146957_ok,t146958_ok,t146959_ok]
  decide +kernel
def t107737 : CertTree := (.advance 3 5 t146955)
theorem t107737_ok : checkTreeNode 11 72 10 [4,0,6,1,9,8,0,0,3,2] [] [] t107737 = true := by
  dsimp only [t107737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146955_ok]
  decide +kernel
def t107736 : CertTree := (.branch false t146951 [(4,t146952),(6,t146953),(7,t146954)])
theorem t107736_ok : checkTreeNode 11 72 10 [4,9,6,1,0,8,0,0,3,2] [] [] t107736 = true := by
  dsimp only [t107736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146951_ok,t146952_ok,t146953_ok,t146954_ok]
  decide +kernel
def t107735 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107735_ok : checkTreeNode 11 72 10 [4,0,6,1,0,8,0,0,3,2] [9] [] t107735 = true := by
  decide +kernel
def t107734 : CertTree := (.branch false t146946 [(1,t146947),(5,t146948),(6,t146949),(7,t146950)])
theorem t107734_ok : checkTreeNode 11 72 10 [4,0,6,1,8,0,0,0,3,2] [] [] t107734 = true := by
  dsimp only [t107734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146946_ok,t146947_ok,t146948_ok,t146949_ok,t146950_ok]
  decide +kernel
def t68343 : CertTree := (.branch false t107766 [(1,t107767),(2,t107768),(5,t107769),(6,t107770)])
theorem t68343_ok : checkTreeNode 11 72 9 [4,0,0,1,6,0,0,8,3,2] [] [] t68343 = true := by
  dsimp only [t68343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107766_ok,t107767_ok,t107768_ok,t107769_ok,t107770_ok]
  decide +kernel
def t68342 : CertTree := (.branch false t107761 [(1,t107762),(2,t107763),(5,t107764),(7,t107765)])
theorem t68342_ok : checkTreeNode 11 72 9 [4,0,0,1,6,0,8,0,3,2] [] [] t68342 = true := by
  dsimp only [t68342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107761_ok,t107762_ok,t107763_ok,t107764_ok,t107765_ok]
  decide +kernel
def t68341 : CertTree := (.branch false t107756 [(1,t107757),(2,t107758),(6,t107759),(7,t107760)])
theorem t68341_ok : checkTreeNode 11 72 9 [4,0,0,1,6,8,0,0,3,2] [] [] t68341 = true := by
  dsimp only [t68341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107756_ok,t107757_ok,t107758_ok,t107759_ok,t107760_ok]
  decide +kernel
def t68340 : CertTree := (.advance 2 4 t107755)
theorem t68340_ok : checkTreeNode 11 72 9 [4,0,8,1,6,0,0,0,3,2] [] [] t68340 = true := by
  dsimp only [t68340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107755_ok]
  decide +kernel
def t68339 : CertTree := (.branch false t107750 [(2,t107751),(5,t107752),(6,t107753),(7,t107754)])
theorem t68339_ok : checkTreeNode 11 72 9 [4,8,0,1,6,0,0,0,3,2] [] [] t68339 = true := by
  dsimp only [t68339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107750_ok,t107751_ok,t107752_ok,t107753_ok,t107754_ok]
  decide +kernel
def t68338 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t68338_ok : checkTreeNode 11 72 9 [4,0,0,1,6,0,0,0,3,2] [8] [] t68338 = true := by
  decide +kernel
def t68337 : CertTree := (.branch false t107745 [(1,t107746),(4,t107747),(5,t107748),(6,t107749)])
theorem t68337_ok : checkTreeNode 11 72 9 [4,0,6,1,0,0,0,8,3,2] [] [] t68337 = true := by
  dsimp only [t68337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107745_ok,t107746_ok,t107747_ok,t107748_ok,t107749_ok]
  decide +kernel
def t68336 : CertTree := (.branch false t107740 [(1,t107741),(4,t107742),(5,t107743),(7,t107744)])
theorem t68336_ok : checkTreeNode 11 72 9 [4,0,6,1,0,0,8,0,3,2] [] [] t68336 = true := by
  dsimp only [t68336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107740_ok,t107741_ok,t107742_ok,t107743_ok,t107744_ok]
  decide +kernel
def t68335 : CertTree := (.branch false t107735 [(1,t107736),(4,t107737),(6,t107738),(7,t107739)])
theorem t68335_ok : checkTreeNode 11 72 9 [4,0,6,1,0,8,0,0,3,2] [] [] t68335 = true := by
  dsimp only [t68335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107735_ok,t107736_ok,t107737_ok,t107738_ok,t107739_ok]
  decide +kernel
def t68334 : CertTree := (.advance 3 5 t107734)
theorem t68334_ok : checkTreeNode 11 72 9 [4,0,6,1,8,0,0,0,3,2] [] [] t68334 = true := by
  dsimp only [t68334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107734_ok]
  decide +kernel
def t68333 : CertTree := (.dual 5 [(1,p 0x154cf3462902946),(1,p 0x1e318c)] [])
theorem t68333_ok : checkTreeNode 11 72 9 [4,8,6,1,0,0,0,0,3,2] [] [] t68333 = true := by
  decide +kernel
def t68332 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t68332_ok : checkTreeNode 11 72 9 [4,0,6,1,0,0,0,0,3,2] [8] [] t68332 = true := by
  decide +kernel
def t36756 : CertTree := (.branch false t68338 [(1,t68339),(2,t68340),(5,t68341),(6,t68342),(7,t68343)])
theorem t36756_ok : checkTreeNode 11 72 8 [4,0,0,1,6,0,0,0,3,2] [] [] t36756 = true := by
  dsimp only [t36756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68338_ok,t68339_ok,t68340_ok,t68341_ok,t68342_ok,t68343_ok]
  decide +kernel
def t36755 : CertTree := (.branch false t68332 [(1,t68333),(4,t68334),(5,t68335),(6,t68336),(7,t68337)])
theorem t36755_ok : checkTreeNode 11 72 8 [4,0,6,1,0,0,0,0,3,2] [] [] t36755 = true := by
  dsimp only [t36755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68332_ok,t68333_ok,t68334_ok,t68335_ok,t68336_ok,t68337_ok]
  decide +kernel
def t17133 : CertTree := (.advance 3 5 t36756)
theorem t17133_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,0,0,3,2] [] [] t17133 = true := by
  dsimp only [t17133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36756_ok]
  decide +kernel
def t17132 : CertTree := (.advance 2 4 t36755)
theorem t17132_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,0,0,3,2] [] [] t17132 = true := by
  dsimp only [t17132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36755_ok]
  decide +kernel
end Pure11L72
