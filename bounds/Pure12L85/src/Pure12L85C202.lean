import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202626 : CertTree := (.conflictDup 2 4 7 9)
theorem t202626_ok : checkTreeNode 12 85 15 [1,10,8,12,5,0,2,14,6,3,4] [] [] t202626 = true := by
  decide +kernel
def t202625 : CertTree := (.conflictDup 0 3 4 6)
theorem t202625_ok : checkTreeNode 12 85 15 [1,10,8,12,5,14,2,0,6,3,4] [] [] t202625 = true := by
  decide +kernel
def t202624 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202624_ok : checkTreeNode 12 85 15 [1,10,8,12,5,0,2,0,6,3,4] [14] [] t202624 = true := by
  decide +kernel
def t189177 : CertTree := (.branch false t202624 [(5,t202625),(7,t202626)])
theorem t189177_ok : checkTreeNode 12 85 14 [1,10,8,12,5,0,2,0,6,3,4] [] [] t189177 = true := by
  dsimp only [t189177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202624_ok,t202625_ok,t202626_ok]
  decide +kernel
def t162638 : CertTree := (.conflictDup 1 3 7 9)
theorem t162638_ok : checkTreeNode 12 85 13 [1,10,8,0,5,0,2,12,6,3,4] [] [] t162638 = true := by
  decide +kernel
def t162637 : CertTree := (.conflictDup 0 3 4 7)
theorem t162637_ok : checkTreeNode 12 85 13 [1,10,8,0,5,12,2,0,6,3,4] [] [] t162637 = true := by
  decide +kernel
def t162636 : CertTree := (.advance 8 11 t189177)
theorem t162636_ok : checkTreeNode 12 85 13 [1,10,8,12,5,0,2,0,6,3,4] [] [] t162636 = true := by
  dsimp only [t162636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189177_ok]
  decide +kernel
def t162635 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t162635_ok : checkTreeNode 12 85 13 [1,10,8,0,5,0,2,0,6,3,4] [12] [] t162635 = true := by
  decide +kernel
def t162634 : CertTree := (.dual 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] [])
theorem t162634_ok : checkTreeNode 12 85 13 [1,8,0,6,5,0,2,12,10,3,4] [] [] t162634 = true := by
  decide +kernel
def t162633 : CertTree := (.conflictDup 4 6 8 11)
theorem t162633_ok : checkTreeNode 12 85 13 [1,8,0,6,5,12,2,0,10,3,4] [] [] t162633 = true := by
  decide +kernel
def t162632 : CertTree := (.dual 8 [(1,p 0x2e520e4473143988),(1,p 0x318c)] [])
theorem t162632_ok : checkTreeNode 12 85 13 [1,8,12,6,5,0,2,0,10,3,4] [] [] t162632 = true := by
  decide +kernel
def t162631 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162631_ok : checkTreeNode 12 85 13 [1,8,0,6,5,0,2,0,10,3,4] [12] [] t162631 = true := by
  decide +kernel
def t124672 : CertTree := (.conflictDup 2 4 7 10)
theorem t124672_ok : checkTreeNode 12 85 12 [1,0,9,10,6,0,2,11,5,3,4] [] [] t124672 = true := by
  decide +kernel
def t124671 : CertTree := (.conflictDup 2 4 4 7)
theorem t124671_ok : checkTreeNode 12 85 12 [1,0,9,10,6,11,2,0,5,3,4] [] [] t124671 = true := by
  decide +kernel
def t124670 : CertTree := (.conflictDup 0 2 8 11)
theorem t124670_ok : checkTreeNode 12 85 12 [1,11,9,10,6,0,2,0,5,3,4] [] [] t124670 = true := by
  decide +kernel
def t124669 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t124669_ok : checkTreeNode 12 85 12 [1,0,9,10,6,0,2,0,5,3,4] [11] [] t124669 = true := by
  decide +kernel
def t124668 : CertTree := (.conflictDup 3 5 7 10)
theorem t124668_ok : checkTreeNode 12 85 12 [1,0,6,10,9,0,2,11,5,3,4] [] [] t124668 = true := by
  decide +kernel
def t124667 : CertTree := (.dual 9998 [(833,p 0x5cb41c520c2105162882),(1667,p 0xa1082)] [])
theorem t124667_ok : checkTreeNode 12 85 12 [1,0,6,10,9,11,2,0,5,3,4] [] [] t124667 = true := by
  decide +kernel
def t124666 : CertTree := (.conflictDup 0 2 8 11)
theorem t124666_ok : checkTreeNode 12 85 12 [1,11,6,10,9,0,2,0,5,3,4] [] [] t124666 = true := by
  decide +kernel
def t124665 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t124665_ok : checkTreeNode 12 85 12 [1,0,6,10,9,0,2,0,5,3,4] [11] [] t124665 = true := by
  decide +kernel
def t124664 : CertTree := (.branch false t162635 [(3,t162636),(5,t162637),(7,t162638)])
theorem t124664_ok : checkTreeNode 12 85 12 [1,10,8,0,5,0,2,0,6,3,4] [] [] t124664 = true := by
  dsimp only [t124664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162635_ok,t162636_ok,t162637_ok,t162638_ok]
  decide +kernel
def t124663 : CertTree := (.branch false t162631 [(2,t162632),(5,t162633),(7,t162634)])
theorem t124663_ok : checkTreeNode 12 85 12 [1,8,0,6,5,0,2,0,10,3,4] [] [] t124663 = true := by
  dsimp only [t124663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162631_ok,t162632_ok,t162633_ok,t162634_ok]
  decide +kernel
def t124662 : CertTree := (.conflictDup 6 8 8 10)
theorem t124662_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,2,11,10,3,4] [] [] t124662 = true := by
  decide +kernel
def t124661 : CertTree := (.conflictDup 5 7 8 10)
theorem t124661_ok : checkTreeNode 12 85 12 [1,8,6,0,5,11,2,0,10,3,4] [] [] t124661 = true := by
  decide +kernel
def t124660 : CertTree := (.conflictDup 2 4 8 11)
theorem t124660_ok : checkTreeNode 12 85 12 [1,8,6,11,5,0,2,0,10,3,4] [] [] t124660 = true := by
  decide +kernel
def t124659 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124659_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,2,0,10,3,4] [11] [] t124659 = true := by
  decide +kernel
def t124658 : CertTree := (.conflictDup 1 3 8 10)
theorem t124658_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,2,10,11,3,4] [] [] t124658 = true := by
  decide +kernel
def t124657 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t124657_ok : checkTreeNode 12 85 12 [1,8,6,0,5,11,2,10,0,3,4] [] [] t124657 = true := by
  decide +kernel
def t124656 : CertTree := (.dual 33 [(1,p 0xb96940b49c89062873103186),(2,p 0x5cb4a05a4e4483143988),(1,p 0x5ca4a04a4e4483143988)] [])
theorem t124656_ok : checkTreeNode 12 85 12 [1,8,6,11,5,0,2,10,0,3,4] [] [] t124656 = true := by
  decide +kernel
def t124655 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124655_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,2,10,0,3,4] [11] [] t124655 = true := by
  decide +kernel
def t87711 : CertTree := (.conflictDup 6 8 8 11)
theorem t87711_ok : checkTreeNode 12 85 11 [1,0,9,0,6,0,2,10,5,3,4] [] [] t87711 = true := by
  decide +kernel
def t87710 : CertTree := (.conflictDup 5 7 8 11)
theorem t87710_ok : checkTreeNode 12 85 11 [1,0,9,0,6,10,2,0,5,3,4] [] [] t87710 = true := by
  decide +kernel
def t87709 : CertTree := (.branch false t124669 [(1,t124670),(5,t124671),(7,t124672)])
theorem t87709_ok : checkTreeNode 12 85 11 [1,0,9,10,6,0,2,0,5,3,4] [] [] t87709 = true := by
  dsimp only [t87709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124669_ok,t124670_ok,t124671_ok,t124672_ok]
  decide +kernel
def t87708 : CertTree := (.dual 10003 [(1429,p 0xb94838f1cc5162906),(4285,p 0x63182108)] [])
theorem t87708_ok : checkTreeNode 12 85 11 [1,10,9,0,6,0,2,0,5,3,4] [] [] t87708 = true := by
  decide +kernel
def t87707 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t87707_ok : checkTreeNode 12 85 11 [1,0,9,0,6,0,2,0,5,3,4] [10] [] t87707 = true := by
  decide +kernel
def t87706 : CertTree := (.conflictDup 6 8 8 11)
theorem t87706_ok : checkTreeNode 12 85 11 [1,0,6,0,9,0,2,10,5,3,4] [] [] t87706 = true := by
  decide +kernel
def t87705 : CertTree := (.conflictDup 5 7 8 11)
theorem t87705_ok : checkTreeNode 12 85 11 [1,0,6,0,9,10,2,0,5,3,4] [] [] t87705 = true := by
  decide +kernel
def t87704 : CertTree := (.branch false t124665 [(1,t124666),(5,t124667),(7,t124668)])
theorem t87704_ok : checkTreeNode 12 85 11 [1,0,6,10,9,0,2,0,5,3,4] [] [] t87704 = true := by
  dsimp only [t87704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124665_ok,t124666_ok,t124667_ok,t124668_ok]
  decide +kernel
def t87703 : CertTree := (.dual 2 [(1,p 0x22420e1cc6122106)] [])
theorem t87703_ok : checkTreeNode 12 85 11 [1,10,6,0,9,0,2,0,5,3,4] [] [] t87703 = true := by
  decide +kernel
def t87702 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t87702_ok : checkTreeNode 12 85 11 [1,0,6,0,9,0,2,0,5,3,4] [10] [] t87702 = true := by
  decide +kernel
def t87701 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t87701_ok : checkTreeNode 12 85 11 [1,0,8,0,5,0,2,10,6,3,4] [] [] t87701 = true := by
  decide +kernel
def t87700 : CertTree := (.dual 10000 [(357,p 0x2e5a0e2d0612828f1c83162882),(357,p 0x990838b14830e1882),(1072,p 0x990838b10830e1882),(357,p 0x890838b10830e1882)] [])
theorem t87700_ok : checkTreeNode 12 85 11 [1,0,8,0,5,10,2,0,6,3,4] [] [] t87700 = true := by
  decide +kernel
def t87699 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x172d0722398a1cc4162882),(1,p 0x890838f1cc50e1882)] [])
theorem t87699_ok : checkTreeNode 12 85 11 [1,0,8,10,5,0,2,0,6,3,4] [] [] t87699 = true := by
  decide +kernel
def t87698 : CertTree := (.advance 0 2 t124664)
theorem t87698_ok : checkTreeNode 12 85 11 [1,10,8,0,5,0,2,0,6,3,4] [] [] t87698 = true := by
  dsimp only [t87698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124664_ok]
  decide +kernel
def t87697 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t87697_ok : checkTreeNode 12 85 11 [1,0,8,0,5,0,2,0,6,3,4] [10] [] t87697 = true := by
  decide +kernel
def t87696 : CertTree := (.advance 3 5 t124663)
theorem t87696_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,2,0,10,3,4] [] [] t87696 = true := by
  dsimp only [t87696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124663_ok]
  decide +kernel
def t87695 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87695_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,2,10,0,3,4] [] [] t87695 = true := by
  decide +kernel
def t87694 : CertTree := (.dual 9999 [(789,p 0x5d72d0712830841442083c518828c2),(264,p 0xba2420e2c318818c2),(1315,p 0x4a52)] [])
theorem t87694_ok : checkTreeNode 12 85 11 [1,8,0,6,5,10,2,0,0,3,4] [] [] t87694 = true := by
  decide +kernel
def t87693 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87693_ok : checkTreeNode 12 85 11 [1,8,10,6,5,0,2,0,0,3,4] [] [] t87693 = true := by
  decide +kernel
def t87692 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87692_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,2,0,0,3,4] [10] [] t87692 = true := by
  decide +kernel
def t87691 : CertTree := (.branch false t124659 [(3,t124660),(5,t124661),(7,t124662)])
theorem t87691_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,2,0,10,3,4] [] [] t87691 = true := by
  dsimp only [t87691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124659_ok,t124660_ok,t124661_ok,t124662_ok]
  decide +kernel
def t87690 : CertTree := (.branch false t124655 [(3,t124656),(5,t124657),(8,t124658)])
theorem t87690_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,2,10,0,3,4] [] [] t87690 = true := by
  dsimp only [t87690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124655_ok,t124656_ok,t124657_ok,t124658_ok]
  decide +kernel
def t87689 : CertTree := (.conflictDup 0 3 4 6)
theorem t87689_ok : checkTreeNode 12 85 11 [1,8,6,0,5,10,2,0,0,3,4] [] [] t87689 = true := by
  decide +kernel
def t87688 : CertTree := (.conflictDup 0 3 3 5)
theorem t87688_ok : checkTreeNode 12 85 11 [1,8,6,10,5,0,2,0,0,3,4] [] [] t87688 = true := by
  decide +kernel
def t87687 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87687_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,2,0,0,3,4] [10] [] t87687 = true := by
  decide +kernel
def t51752 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t51752_ok : checkTreeNode 12 85 10 [1,0,0,0,6,0,2,9,5,3,4] [] [] t51752 = true := by
  decide +kernel
def t51751 : CertTree := (.dual 10007 [(455,p 0x5cb41c5a0c2d052279a3082),(1136,p 0x1121071638e1882),(454,p 0x1638a1082)] [])
theorem t51751_ok : checkTreeNode 12 85 10 [1,0,0,0,6,9,2,0,5,3,4] [] [] t51751 = true := by
  decide +kernel
def t51750 : CertTree := (.dual 8 [(1,p 0x5cb41c78e62873105922082),(1,p 0x731838a1082)] [])
theorem t51750_ok : checkTreeNode 12 85 10 [1,0,0,9,6,0,2,0,5,3,4] [] [] t51750 = true := by
  decide +kernel
def t51749 : CertTree := (.branch false t87707 [(1,t87708),(3,t87709),(5,t87710),(7,t87711)])
theorem t51749_ok : checkTreeNode 12 85 10 [1,0,9,0,6,0,2,0,5,3,4] [] [] t51749 = true := by
  dsimp only [t51749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87707_ok,t87708_ok,t87709_ok,t87710_ok,t87711_ok]
  decide +kernel
def t51748 : CertTree := (.dual 10001 [(667,p 0x5cb41c88e628f2c418820c2),(666,p 0x54a41c78e628b24318818c2),(1334,p 0x1cc61218c6),(1333,p 0x1218c6)] [])
theorem t51748_ok : checkTreeNode 12 85 10 [1,9,0,0,6,0,2,0,5,3,4] [] [] t51748 = true := by
  decide +kernel
def t51747 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t51747_ok : checkTreeNode 12 85 10 [1,0,0,0,6,0,2,0,5,3,4] [9] [] t51747 = true := by
  decide +kernel
def t51746 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t51746_ok : checkTreeNode 12 85 10 [1,0,6,0,0,0,2,9,5,3,4] [] [] t51746 = true := by
  decide +kernel
def t51745 : CertTree := (.dual 10001 [(185,p 0x5cb41c520c3cf1c83122082),(556,p 0x5cb41c520c3cf1483122082),(185,p 0x5cb41c4a0c3cf1483122082),(2222,p 0xb10840a1082)] [])
theorem t51745_ok : checkTreeNode 12 85 10 [1,0,6,0,0,9,2,0,5,3,4] [] [] t51745 = true := by
  decide +kernel
def t51744 : CertTree := (.branch false t87702 [(1,t87703),(3,t87704),(5,t87705),(7,t87706)])
theorem t51744_ok : checkTreeNode 12 85 10 [1,0,6,0,9,0,2,0,5,3,4] [] [] t51744 = true := by
  dsimp only [t51744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87702_ok,t87703_ok,t87704_ok,t87705_ok,t87706_ok]
  decide +kernel
def t51743 : CertTree := (.dual 9998 [(588,p 0x5cb41c99e394814a3122082),(588,p 0x5ca41c79e294814a3122082),(1471,p 0xf14a50a1082)] [])
theorem t51743_ok : checkTreeNode 12 85 10 [1,0,6,9,0,0,2,0,5,3,4] [] [] t51743 = true := by
  decide +kernel
def t51742 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t51742_ok : checkTreeNode 12 85 10 [1,9,6,0,0,0,2,0,5,3,4] [] [] t51742 = true := by
  decide +kernel
def t51741 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t51741_ok : checkTreeNode 12 85 10 [1,0,6,0,0,0,2,0,5,3,4] [9] [] t51741 = true := by
  decide +kernel
def t51740 : CertTree := (.branch false t87697 [(1,t87698),(3,t87699),(5,t87700),(7,t87701)])
theorem t51740_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,2,0,6,3,4] [] [] t51740 = true := by
  dsimp only [t51740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87697_ok,t87698_ok,t87699_ok,t87700_ok,t87701_ok]
  decide +kernel
def t51739 : CertTree := (.branch false t87692 [(2,t87693),(5,t87694),(7,t87695),(8,t87696)])
theorem t51739_ok : checkTreeNode 12 85 10 [1,8,0,6,5,0,2,0,0,3,4] [] [] t51739 = true := by
  dsimp only [t51739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87692_ok,t87693_ok,t87694_ok,t87695_ok,t87696_ok]
  decide +kernel
def t51738 : CertTree := (.conflictDup 6 8 8 10)
theorem t51738_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,9,8,3,4] [] [] t51738 = true := by
  decide +kernel
def t51737 : CertTree := (.conflictDup 5 7 8 10)
theorem t51737_ok : checkTreeNode 12 85 10 [1,0,6,0,5,9,2,0,8,3,4] [] [] t51737 = true := by
  decide +kernel
def t51736 : CertTree := (.conflictDup 2 4 8 11)
theorem t51736_ok : checkTreeNode 12 85 10 [1,0,6,9,5,0,2,0,8,3,4] [] [] t51736 = true := by
  decide +kernel
def t51735 : CertTree := (.conflictDup 1 3 8 11)
theorem t51735_ok : checkTreeNode 12 85 10 [1,9,6,0,5,0,2,0,8,3,4] [] [] t51735 = true := by
  decide +kernel
def t51734 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t51734_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,0,8,3,4] [9] [] t51734 = true := by
  decide +kernel
def t51733 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51733_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,8,9,3,4] [] [] t51733 = true := by
  decide +kernel
def t51732 : CertTree := (.dual 10002 [(244,p 0x2e5a502d271693111c831a3082),(366,p 0x2e5a502d2716930f1c83122082),(1341,p 0x14948910830e1882)] [])
theorem t51732_ok : checkTreeNode 12 85 10 [1,0,6,0,5,9,2,8,0,3,4] [] [] t51732 = true := by
  decide +kernel
def t51731 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t51731_ok : checkTreeNode 12 85 10 [1,0,6,9,5,0,2,8,0,3,4] [] [] t51731 = true := by
  decide +kernel
def t51730 : CertTree := (.conflictDup 0 2 6 8)
theorem t51730_ok : checkTreeNode 12 85 10 [1,9,6,0,5,0,2,8,0,3,4] [] [] t51730 = true := by
  decide +kernel
def t51729 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51729_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,2,8,0,3,4] [9] [] t51729 = true := by
  decide +kernel
def t51728 : CertTree := (.branch false t87687 [(3,t87688),(5,t87689),(7,t87690),(8,t87691)])
theorem t51728_ok : checkTreeNode 12 85 10 [1,8,6,0,5,0,2,0,0,3,4] [] [] t51728 = true := by
  dsimp only [t51728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87687_ok,t87688_ok,t87689_ok,t87690_ok,t87691_ok]
  decide +kernel
def t27195 : CertTree := (.branch false t51747 [(1,t51748),(2,t51749),(3,t51750),(5,t51751),(7,t51752)])
theorem t27195_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,2,0,5,3,4] [] [] t27195 = true := by
  dsimp only [t27195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51747_ok,t51748_ok,t51749_ok,t51750_ok,t51751_ok,t51752_ok]
  decide +kernel
def t27194 : CertTree := (.branch false t51741 [(1,t51742),(3,t51743),(4,t51744),(5,t51745),(7,t51746)])
theorem t27194_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,2,0,5,3,4] [] [] t27194 = true := by
  dsimp only [t27194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51741_ok,t51742_ok,t51743_ok,t51744_ok,t51745_ok,t51746_ok]
  decide +kernel
def t27193 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t27193_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,2,8,6,3,4] [] [] t27193 = true := by
  decide +kernel
def t27192 : CertTree := (.conflictDup 4 6 8 11)
theorem t27192_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,2,0,6,3,4] [] [] t27192 = true := by
  decide +kernel
def t27191 : CertTree := (.conflictDup 3 5 8 11)
theorem t27191_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,2,0,6,3,4] [] [] t27191 = true := by
  decide +kernel
def t27190 : CertTree := (.advance 8 10 t51740)
theorem t27190_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,2,0,6,3,4] [] [] t27190 = true := by
  dsimp only [t27190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51740_ok]
  decide +kernel
def t27189 : CertTree := (.conflictDup 0 2 8 10)
theorem t27189_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,2,0,6,3,4] [] [] t27189 = true := by
  decide +kernel
def t27188 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t27188_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,2,0,6,3,4] [8] [] t27188 = true := by
  decide +kernel
def t27187 : CertTree := (.conflictDup 3 5 8 10)
theorem t27187_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,2,0,8,3,4] [] [] t27187 = true := by
  decide +kernel
def t27186 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t27186_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,2,8,0,3,4] [] [] t27186 = true := by
  decide +kernel
def t27185 : CertTree := (.dual 13 [(1,p 0x5d72d071283084146962882),(1,p 0x1744841c38e1882)] [])
theorem t27185_ok : checkTreeNode 12 85 9 [1,0,0,6,5,8,2,0,0,3,4] [] [] t27185 = true := by
  decide +kernel
def t27184 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27184_ok : checkTreeNode 12 85 9 [1,0,8,6,5,0,2,0,0,3,4] [] [] t27184 = true := by
  decide +kernel
def t27183 : CertTree := (.advance 0 2 t51739)
theorem t27183_ok : checkTreeNode 12 85 9 [1,8,0,6,5,0,2,0,0,3,4] [] [] t27183 = true := by
  dsimp only [t27183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51739_ok]
  decide +kernel
def t27182 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t27182_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,2,0,0,3,4] [8] [] t27182 = true := by
  decide +kernel
def t27181 : CertTree := (.branch false t51734 [(1,t51735),(3,t51736),(5,t51737),(7,t51738)])
theorem t27181_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,2,0,8,3,4] [] [] t27181 = true := by
  dsimp only [t27181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51734_ok,t51735_ok,t51736_ok,t51737_ok,t51738_ok]
  decide +kernel
def t27180 : CertTree := (.branch false t51729 [(1,t51730),(3,t51731),(5,t51732),(8,t51733)])
theorem t27180_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,2,8,0,3,4] [] [] t27180 = true := by
  dsimp only [t27180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51729_ok,t51730_ok,t51731_ok,t51732_ok,t51733_ok]
  decide +kernel
def t27179 : CertTree := (.dual 10009 [(125,p 0xbae5a0e2d0616829120831e3882),(188,p 0xbae5a0e2d0614829120831e3882),(125,p 0xbae5a0e2d061482911c831a3082),(1250,p 0xba2420e14840e1882)] [])
theorem t27179_ok : checkTreeNode 12 85 9 [1,0,6,0,5,8,2,0,0,3,4] [] [] t27179 = true := by
  decide +kernel
def t27178 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27178_ok : checkTreeNode 12 85 9 [1,0,6,8,5,0,2,0,0,3,4] [] [] t27178 = true := by
  decide +kernel
def t27177 : CertTree := (.advance 0 2 t51728)
theorem t27177_ok : checkTreeNode 12 85 9 [1,8,6,0,5,0,2,0,0,3,4] [] [] t27177 = true := by
  dsimp only [t27177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51728_ok]
  decide +kernel
def t27176 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t27176_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,2,0,0,3,4] [8] [] t27176 = true := by
  decide +kernel
def t13622 : CertTree := (.advance 8 10 t27195)
theorem t13622_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,2,0,5,3,4] [] [] t13622 = true := by
  dsimp only [t13622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27195_ok]
  decide +kernel
def t13621 : CertTree := (.advance 8 10 t27194)
theorem t13621_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,2,0,5,3,4] [] [] t13621 = true := by
  dsimp only [t13621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27194_ok]
  decide +kernel
def t13620 : CertTree := (.branch false t27188 [(1,t27189),(2,t27190),(3,t27191),(5,t27192),(7,t27193)])
theorem t13620_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,2,0,6,3,4] [] [] t13620 = true := by
  dsimp only [t13620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27188_ok,t27189_ok,t27190_ok,t27191_ok,t27192_ok,t27193_ok]
  decide +kernel
def t13619 : CertTree := (.branch false t27182 [(1,t27183),(2,t27184),(5,t27185),(7,t27186),(8,t27187)])
theorem t13619_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,2,0,0,3,4] [] [] t13619 = true := by
  dsimp only [t13619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27182_ok,t27183_ok,t27184_ok,t27185_ok,t27186_ok,t27187_ok]
  decide +kernel
def t13618 : CertTree := (.branch false t27176 [(1,t27177),(3,t27178),(5,t27179),(7,t27180),(8,t27181)])
theorem t13618_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,2,0,0,3,4] [] [] t13618 = true := by
  dsimp only [t13618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27176_ok,t27177_ok,t27178_ok,t27179_ok,t27180_ok,t27181_ok]
  decide +kernel
def t6151 : CertTree := (.conflictDup 6 8 8 10)
theorem t6151_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,6,5,3,4] [] [] t6151 = true := by
  decide +kernel
def t6150 : CertTree := (.conflictDup 5 7 8 10)
theorem t6150_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,2,0,5,3,4] [] [] t6150 = true := by
  decide +kernel
def t6149 : CertTree := (.advance 9 11 t13622)
theorem t6149_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,2,0,5,3,4] [] [] t6149 = true := by
  dsimp only [t6149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13622_ok]
  decide +kernel
def t6148 : CertTree := (.dual 20 [(1,p 0xb9683933c72905962882),(1,p 0xb9683933c72905922082),(1,p 0xf2c529048a1082),(2,p 0x34529438a1082)] [])
theorem t6148_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,2,0,5,3,4] [] [] t6148 = true := by
  decide +kernel
def t6147 : CertTree := (.advance 9 11 t13621)
theorem t6147_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,2,0,5,3,4] [] [] t6147 = true := by
  dsimp only [t6147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13621_ok]
  decide +kernel
def t6146 : CertTree := (.conflictDup 0 2 9 11)
theorem t6146_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,2,0,5,3,4] [] [] t6146 = true := by
  decide +kernel
def t6145 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t6145_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,0,5,3,4] [6] [] t6145 = true := by
  decide +kernel
def t6144 : CertTree := (.advance 9 11 t13620)
theorem t6144_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,6,3,4] [] [] t6144 = true := by
  dsimp only [t6144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13620_ok]
  decide +kernel
def t6143 : CertTree := (.dual 10002 [(152,p 0x172d2816939728c5227962882),(303,p 0x172d2816939324c51e6962882),(151,p 0x172d2816939320c51e6962882),(303,p 0x172d2816939320c51e5962882),(1061,p 0x38a1082)] [])
theorem t6143_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,6,0,3,4] [] [] t6143 = true := by
  decide +kernel
def t6142 : CertTree := (.dual 10005 [(387,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175ca41c420c21051e58e1882),(77,p 0x5d121071a38e1882),(1109,p 0x5d121071638e1882),(77,p 0x2e421014840a1082),(129,p 0x421010840a1082)] [])
theorem t6142_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,2,0,0,3,4] [] [] t6142 = true := by
  decide +kernel
def t6141 : CertTree := (.advance 9 11 t13619)
theorem t6141_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,2,0,0,3,4] [] [] t6141 = true := by
  dsimp only [t6141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13619_ok]
  decide +kernel
def t6140 : CertTree := (.advance 9 11 t13618)
theorem t6140_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,2,0,0,3,4] [] [] t6140 = true := by
  dsimp only [t6140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13618_ok]
  decide +kernel
def t6139 : CertTree := (.conflictDup 0 2 9 11)
theorem t6139_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,2,0,0,3,4] [] [] t6139 = true := by
  decide +kernel
def t6138 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t6138_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,2,0,0,3,4] [6] [] t6138 = true := by
  decide +kernel
def t2293 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t2293_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,2,0,0,0,3] [5] [] t2293 = true := by
  decide +kernel
def t2283 : CertTree := (.branch false t6145 [(1,t6146),(2,t6147),(3,t6148),(4,t6149),(5,t6150),(7,t6151)])
theorem t2283_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,5,3,4] [] [] t2283 = true := by
  dsimp only [t2283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6145_ok,t6146_ok,t6147_ok,t6148_ok,t6149_ok,t6150_ok,t6151_ok]
  decide +kernel
def t2282 : CertTree := (.conflictDup 6 8 9 11)
theorem t2282_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,5,0,3,4] [] [] t2282 = true := by
  decide +kernel
def t2281 : CertTree := (.conflictDup 5 7 9 11)
theorem t2281_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,2,0,0,3,4] [] [] t2281 = true := by
  decide +kernel
def t2280 : CertTree := (.branch false t6138 [(1,t6139),(2,t6140),(3,t6141),(5,t6142),(7,t6143),(8,t6144)])
theorem t2280_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,2,0,0,3,4] [] [] t2280 = true := by
  dsimp only [t2280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6138_ok,t6139_ok,t6140_ok,t6141_ok,t6142_ok,t6143_ok,t6144_ok]
  decide +kernel
end Pure12L85
