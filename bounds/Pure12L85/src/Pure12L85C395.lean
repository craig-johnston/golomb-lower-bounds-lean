import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210856 : CertTree := (.conflictDup 1 4 8 11)
theorem t210856_ok : checkTreeNode 12 85 17 [2,8,1,14,12,5,13,6,16,4,3] [] [] t210856 = true := by
  decide +kernel
def t210855 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210855_ok : checkTreeNode 12 85 17 [2,8,1,14,12,5,13,6,0,4,3] [16] [] t210855 = true := by
  decide +kernel
def t210111 : CertTree := (.conflictDup 5 7 8 10)
theorem t210111_ok : checkTreeNode 12 85 16 [2,9,1,0,6,14,5,8,15,4,3] [] [] t210111 = true := by
  decide +kernel
def t210110 : CertTree := (.conflictDup 0 4 5 8)
theorem t210110_ok : checkTreeNode 12 85 16 [2,9,1,15,6,14,5,8,0,4,3] [] [] t210110 = true := by
  decide +kernel
def t210109 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210109_ok : checkTreeNode 12 85 16 [2,9,1,0,6,14,5,8,0,4,3] [15] [] t210109 = true := by
  decide +kernel
def t210108 : CertTree := (.conflictDup 6 8 8 11)
theorem t210108_ok : checkTreeNode 12 85 16 [2,9,1,0,8,5,15,6,14,4,3] [] [] t210108 = true := by
  decide +kernel
def t210107 : CertTree := (.conflictDup 0 4 7 11)
theorem t210107_ok : checkTreeNode 12 85 16 [2,9,1,15,8,5,0,6,14,4,3] [] [] t210107 = true := by
  decide +kernel
def t210106 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210106_ok : checkTreeNode 12 85 16 [2,9,1,0,8,5,0,6,14,4,3] [15] [] t210106 = true := by
  decide +kernel
def t210105 : CertTree := (.conflictDup 5 7 8 10)
theorem t210105_ok : checkTreeNode 12 85 16 [2,9,1,0,8,5,14,6,15,4,3] [] [] t210105 = true := by
  decide +kernel
def t210104 : CertTree := (.conflictDup 1 4 5 8)
theorem t210104_ok : checkTreeNode 12 85 16 [2,9,1,15,8,5,14,6,0,4,3] [] [] t210104 = true := by
  decide +kernel
def t210103 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210103_ok : checkTreeNode 12 85 16 [2,9,1,0,8,5,14,6,0,4,3] [15] [] t210103 = true := by
  decide +kernel
def t210102 : CertTree := (.branch false t210855 [(8,t210856)])
theorem t210102_ok : checkTreeNode 12 85 16 [2,8,1,14,12,5,13,6,0,4,3] [] [] t210102 = true := by
  dsimp only [t210102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210855_ok,t210856_ok]
  decide +kernel
def t207682 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902)] [])
theorem t207682_ok : checkTreeNode 12 85 15 [2,9,1,0,6,0,5,8,14,4,3] [] [] t207682 = true := by
  decide +kernel
def t207681 : CertTree := (.branch false t210109 [(3,t210110),(8,t210111)])
theorem t207681_ok : checkTreeNode 12 85 15 [2,9,1,0,6,14,5,8,0,4,3] [] [] t207681 = true := by
  dsimp only [t207681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210109_ok,t210110_ok,t210111_ok]
  decide +kernel
def t207680 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t207680_ok : checkTreeNode 12 85 15 [2,9,1,14,6,0,5,8,0,4,3] [] [] t207680 = true := by
  decide +kernel
def t207679 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t207679_ok : checkTreeNode 12 85 15 [2,9,1,0,6,0,5,8,0,4,3] [14] [] t207679 = true := by
  decide +kernel
def t207678 : CertTree := (.conflictDup 5 7 8 10)
theorem t207678_ok : checkTreeNode 12 85 15 [2,8,1,0,6,13,5,12,14,4,3] [] [] t207678 = true := by
  decide +kernel
def t207677 : CertTree := (.dual 2 [(1,p 0x5252)] [])
theorem t207677_ok : checkTreeNode 12 85 15 [2,8,1,14,6,13,5,12,0,4,3] [] [] t207677 = true := by
  decide +kernel
def t207676 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207676_ok : checkTreeNode 12 85 15 [2,8,1,0,6,13,5,12,0,4,3] [14] [] t207676 = true := by
  decide +kernel
def t207675 : CertTree := (.branch false t210106 [(3,t210107),(6,t210108)])
theorem t207675_ok : checkTreeNode 12 85 15 [2,9,1,0,8,5,0,6,14,4,3] [] [] t207675 = true := by
  dsimp only [t207675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210106_ok,t210107_ok,t210108_ok]
  decide +kernel
def t207674 : CertTree := (.branch false t210103 [(3,t210104),(8,t210105)])
theorem t207674_ok : checkTreeNode 12 85 15 [2,9,1,0,8,5,14,6,0,4,3] [] [] t207674 = true := by
  dsimp only [t207674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210103_ok,t210104_ok,t210105_ok]
  decide +kernel
def t207673 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t207673_ok : checkTreeNode 12 85 15 [2,9,1,14,8,5,0,6,0,4,3] [] [] t207673 = true := by
  decide +kernel
def t207672 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t207672_ok : checkTreeNode 12 85 15 [2,9,1,0,8,5,0,6,0,4,3] [14] [] t207672 = true := by
  decide +kernel
def t207671 : CertTree := (.conflictDup 5 7 8 10)
theorem t207671_ok : checkTreeNode 12 85 15 [2,8,1,0,12,5,13,6,14,4,3] [] [] t207671 = true := by
  decide +kernel
def t207670 : CertTree := (.advance 2 4 t210102)
theorem t207670_ok : checkTreeNode 12 85 15 [2,8,1,14,12,5,13,6,0,4,3] [] [] t207670 = true := by
  dsimp only [t207670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210102_ok]
  decide +kernel
def t207669 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207669_ok : checkTreeNode 12 85 15 [2,8,1,0,12,5,13,6,0,4,3] [14] [] t207669 = true := by
  decide +kernel
def t200869 : CertTree := (.branch false t207679 [(3,t207680),(5,t207681),(8,t207682)])
theorem t200869_ok : checkTreeNode 12 85 14 [2,9,1,0,6,0,5,8,0,4,3] [] [] t200869 = true := by
  dsimp only [t200869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207679_ok,t207680_ok,t207681_ok,t207682_ok]
  decide +kernel
def t200868 : CertTree := (.conflictDup 6 8 8 10)
theorem t200868_ok : checkTreeNode 12 85 14 [2,8,1,0,6,0,5,12,13,4,3] [] [] t200868 = true := by
  decide +kernel
def t200867 : CertTree := (.branch false t207676 [(3,t207677),(8,t207678)])
theorem t200867_ok : checkTreeNode 12 85 14 [2,8,1,0,6,13,5,12,0,4,3] [] [] t200867 = true := by
  dsimp only [t200867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207676_ok,t207677_ok,t207678_ok]
  decide +kernel
def t200866 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200866_ok : checkTreeNode 12 85 14 [2,8,1,13,6,0,5,12,0,4,3] [] [] t200866 = true := by
  decide +kernel
def t200865 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t200865_ok : checkTreeNode 12 85 14 [2,8,1,0,6,0,5,12,0,4,3] [13] [] t200865 = true := by
  decide +kernel
def t200864 : CertTree := (.branch false t207672 [(3,t207673),(6,t207674),(8,t207675)])
theorem t200864_ok : checkTreeNode 12 85 14 [2,9,1,0,8,5,0,6,0,4,3] [] [] t200864 = true := by
  dsimp only [t200864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207672_ok,t207673_ok,t207674_ok,t207675_ok]
  decide +kernel
def t200863 : CertTree := (.conflictDup 4 6 8 10)
theorem t200863_ok : checkTreeNode 12 85 14 [2,8,1,0,12,5,0,6,13,4,3] [] [] t200863 = true := by
  decide +kernel
def t200862 : CertTree := (.branch false t207669 [(3,t207670),(8,t207671)])
theorem t200862_ok : checkTreeNode 12 85 14 [2,8,1,0,12,5,13,6,0,4,3] [] [] t200862 = true := by
  dsimp only [t200862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207669_ok,t207670_ok,t207671_ok]
  decide +kernel
def t200861 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t200861_ok : checkTreeNode 12 85 14 [2,8,1,13,12,5,0,6,0,4,3] [] [] t200861 = true := by
  decide +kernel
def t200860 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200860_ok : checkTreeNode 12 85 14 [2,8,1,0,12,5,0,6,0,4,3] [13] [] t200860 = true := by
  decide +kernel
def t184968 : CertTree := (.advance 6 8 t200869)
theorem t184968_ok : checkTreeNode 12 85 13 [2,9,1,0,6,0,5,8,0,4,3] [] [] t184968 = true := by
  dsimp only [t184968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200869_ok]
  decide +kernel
def t184967 : CertTree := (.dual 10001 [(1429,p 0x1321071e398a2c520c2104),(1428,p 0x890838f18c5122106)] [])
theorem t184967_ok : checkTreeNode 12 85 13 [2,8,1,0,6,0,5,0,12,4,3] [] [] t184967 = true := by
  decide +kernel
def t184966 : CertTree := (.branch false t200865 [(3,t200866),(5,t200867),(8,t200868)])
theorem t184966_ok : checkTreeNode 12 85 13 [2,8,1,0,6,0,5,12,0,4,3] [] [] t184966 = true := by
  dsimp only [t184966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200865_ok,t200866_ok,t200867_ok,t200868_ok]
  decide +kernel
def t184965 : CertTree := (.dual 4 [(1,p 0x5d12107162906),(1,p 0x264210)] [])
theorem t184965_ok : checkTreeNode 12 85 13 [2,8,1,0,6,12,5,0,0,4,3] [] [] t184965 = true := by
  decide +kernel
def t184964 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t184964_ok : checkTreeNode 12 85 13 [2,8,1,12,6,0,5,0,0,4,3] [] [] t184964 = true := by
  decide +kernel
def t184963 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t184963_ok : checkTreeNode 12 85 13 [2,8,1,0,6,0,5,0,0,4,3] [12] [] t184963 = true := by
  decide +kernel
def t184962 : CertTree := (.advance 4 6 t200864)
theorem t184962_ok : checkTreeNode 12 85 13 [2,9,1,0,8,5,0,6,0,4,3] [] [] t184962 = true := by
  dsimp only [t184962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200864_ok]
  decide +kernel
def t184961 : CertTree := (.dual 3 [(1,p 0x4473986922106)] [])
theorem t184961_ok : checkTreeNode 12 85 13 [2,8,1,0,0,5,0,6,12,4,3] [] [] t184961 = true := by
  decide +kernel
def t184960 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t184960_ok : checkTreeNode 12 85 13 [2,8,1,0,0,5,12,6,0,4,3] [] [] t184960 = true := by
  decide +kernel
def t184959 : CertTree := (.branch false t200860 [(3,t200861),(6,t200862),(8,t200863)])
theorem t184959_ok : checkTreeNode 12 85 13 [2,8,1,0,12,5,0,6,0,4,3] [] [] t184959 = true := by
  dsimp only [t184959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200860_ok,t200861_ok,t200862_ok,t200863_ok]
  decide +kernel
def t184958 : CertTree := (.dual 10002 [(667,p 0x172d282241cc3c62903146),(1333,p 0xb92941120e61a2948),(667,p 0x4a523c7398314a)] [])
theorem t184958_ok : checkTreeNode 12 85 13 [2,8,1,12,0,5,0,6,0,4,3] [] [] t184958 = true := by
  decide +kernel
def t184957 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t184957_ok : checkTreeNode 12 85 13 [2,8,1,0,0,5,0,6,0,4,3] [12] [] t184957 = true := by
  decide +kernel
def t155798 : CertTree := (.advance 0 3 t184968)
theorem t155798_ok : checkTreeNode 12 85 12 [2,9,1,0,6,0,5,8,0,4,3] [] [] t155798 = true := by
  dsimp only [t155798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184968_ok]
  decide +kernel
def t155797 : CertTree := (.branch false t184963 [(3,t184964),(5,t184965),(7,t184966),(8,t184967)])
theorem t155797_ok : checkTreeNode 12 85 12 [2,8,1,0,6,0,5,0,0,4,3] [] [] t155797 = true := by
  dsimp only [t155797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184963_ok,t184964_ok,t184965_ok,t184966_ok,t184967_ok]
  decide +kernel
def t155796 : CertTree := (.advance 0 3 t184962)
theorem t155796_ok : checkTreeNode 12 85 12 [2,9,1,0,8,5,0,6,0,4,3] [] [] t155796 = true := by
  dsimp only [t155796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184962_ok]
  decide +kernel
def t155795 : CertTree := (.branch false t184957 [(3,t184958),(4,t184959),(6,t184960),(8,t184961)])
theorem t155795_ok : checkTreeNode 12 85 12 [2,8,1,0,0,5,0,6,0,4,3] [] [] t155795 = true := by
  dsimp only [t155795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184957_ok,t184958_ok,t184959_ok,t184960_ok,t184961_ok]
  decide +kernel
def t115722 : CertTree := (.conflictDup 4 6 8 11)
theorem t115722_ok : checkTreeNode 12 85 11 [2,0,1,0,8,9,5,6,10,4,3] [] [] t115722 = true := by
  decide +kernel
def t115721 : CertTree := (.conflictDup 2 4 6 8)
theorem t115721_ok : checkTreeNode 12 85 11 [2,0,1,10,8,9,5,6,0,4,3] [] [] t115721 = true := by
  decide +kernel
def t115720 : CertTree := (.conflictDup 1 3 6 8)
theorem t115720_ok : checkTreeNode 12 85 11 [2,10,1,0,8,9,5,6,0,4,3] [] [] t115720 = true := by
  decide +kernel
def t115719 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115719_ok : checkTreeNode 12 85 11 [2,0,1,0,8,9,5,6,0,4,3] [10] [] t115719 = true := by
  decide +kernel
def t115718 : CertTree := (.conflictDup 5 7 8 10)
theorem t115718_ok : checkTreeNode 12 85 11 [2,0,1,0,6,9,5,8,10,4,3] [] [] t115718 = true := by
  decide +kernel
def t115717 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115717_ok : checkTreeNode 12 85 11 [2,0,1,10,6,9,5,8,0,4,3] [] [] t115717 = true := by
  decide +kernel
def t115716 : CertTree := (.conflictDup 0 3 6 8)
theorem t115716_ok : checkTreeNode 12 85 11 [2,10,1,0,6,9,5,8,0,4,3] [] [] t115716 = true := by
  decide +kernel
def t115715 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115715_ok : checkTreeNode 12 85 11 [2,0,1,0,6,9,5,8,0,4,3] [10] [] t115715 = true := by
  decide +kernel
def t115714 : CertTree := (.advance 0 2 t155798)
theorem t115714_ok : checkTreeNode 12 85 11 [2,9,1,0,6,0,5,8,0,4,3] [] [] t115714 = true := by
  dsimp only [t115714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155798_ok]
  decide +kernel
def t115713 : CertTree := (.advance 0 3 t155797)
theorem t115713_ok : checkTreeNode 12 85 11 [2,8,1,0,6,0,5,0,0,4,3] [] [] t115713 = true := by
  dsimp only [t115713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155797_ok]
  decide +kernel
def t115712 : CertTree := (.conflictDup 5 7 8 10)
theorem t115712_ok : checkTreeNode 12 85 11 [2,0,1,0,8,5,9,6,10,4,3] [] [] t115712 = true := by
  decide +kernel
def t115711 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115711_ok : checkTreeNode 12 85 11 [2,0,1,10,8,5,9,6,0,4,3] [] [] t115711 = true := by
  decide +kernel
def t115710 : CertTree := (.conflictDup 0 3 4 6)
theorem t115710_ok : checkTreeNode 12 85 11 [2,10,1,0,8,5,9,6,0,4,3] [] [] t115710 = true := by
  decide +kernel
def t115709 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115709_ok : checkTreeNode 12 85 11 [2,0,1,0,8,5,9,6,0,4,3] [10] [] t115709 = true := by
  decide +kernel
def t115708 : CertTree := (.advance 0 2 t155796)
theorem t115708_ok : checkTreeNode 12 85 11 [2,9,1,0,8,5,0,6,0,4,3] [] [] t115708 = true := by
  dsimp only [t115708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155796_ok]
  decide +kernel
def t115707 : CertTree := (.advance 0 3 t155795)
theorem t115707_ok : checkTreeNode 12 85 11 [2,8,1,0,0,5,0,6,0,4,3] [] [] t115707 = true := by
  dsimp only [t115707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155795_ok]
  decide +kernel
def t115706 : CertTree := (.conflictDup 6 8 8 11)
theorem t115706_ok : checkTreeNode 12 85 11 [2,0,1,0,6,5,9,8,10,4,3] [] [] t115706 = true := by
  decide +kernel
def t115705 : CertTree := (.conflictDup 2 5 6 8)
theorem t115705_ok : checkTreeNode 12 85 11 [2,0,1,10,6,5,9,8,0,4,3] [] [] t115705 = true := by
  decide +kernel
def t115704 : CertTree := (.conflictDup 1 3 4 6)
theorem t115704_ok : checkTreeNode 12 85 11 [2,10,1,0,6,5,9,8,0,4,3] [] [] t115704 = true := by
  decide +kernel
def t115703 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115703_ok : checkTreeNode 12 85 11 [2,0,1,0,6,5,9,8,0,4,3] [10] [] t115703 = true := by
  decide +kernel
def t76506 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76506_ok : checkTreeNode 12 85 10 [2,0,1,0,8,0,5,6,9,4,3] [] [] t76506 = true := by
  decide +kernel
def t76505 : CertTree := (.branch false t115719 [(1,t115720),(3,t115721),(8,t115722)])
theorem t76505_ok : checkTreeNode 12 85 10 [2,0,1,0,8,9,5,6,0,4,3] [] [] t76505 = true := by
  dsimp only [t76505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115719_ok,t115720_ok,t115721_ok,t115722_ok]
  decide +kernel
def t76504 : CertTree := (.dual 10000 [(117,p 0x5cb4a05a4e4c831439881cc3162882),(430,p 0x5cb4a05a4e4c8314398818c3162882),(117,p 0x5cb4a05a4e448314398818c3162882),(78,p 0x172d281693911cc5122082),(860,p 0x16948f18c50e1882),(195,p 0x4a521cc60e1882)] [])
theorem t76504_ok : checkTreeNode 12 85 10 [2,0,1,9,8,0,5,6,0,4,3] [] [] t76504 = true := by
  decide +kernel
def t76503 : CertTree := (.conflictDup 0 2 6 8)
theorem t76503_ok : checkTreeNode 12 85 10 [2,9,1,0,8,0,5,6,0,4,3] [] [] t76503 = true := by
  decide +kernel
def t76502 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76502_ok : checkTreeNode 12 85 10 [2,0,1,0,8,0,5,6,0,4,3] [9] [] t76502 = true := by
  decide +kernel
def t76501 : CertTree := (.conflictDup 6 8 8 10)
theorem t76501_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,5,8,9,4,3] [] [] t76501 = true := by
  decide +kernel
def t76500 : CertTree := (.branch false t115715 [(1,t115716),(3,t115717),(8,t115718)])
theorem t76500_ok : checkTreeNode 12 85 10 [2,0,1,0,6,9,5,8,0,4,3] [] [] t76500 = true := by
  dsimp only [t76500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115715_ok,t115716_ok,t115717_ok,t115718_ok]
  decide +kernel
def t76499 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76499_ok : checkTreeNode 12 85 10 [2,0,1,9,6,0,5,8,0,4,3] [] [] t76499 = true := by
  decide +kernel
def t76498 : CertTree := (.advance 1 3 t115714)
theorem t76498_ok : checkTreeNode 12 85 10 [2,9,1,0,6,0,5,8,0,4,3] [] [] t76498 = true := by
  dsimp only [t76498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115714_ok]
  decide +kernel
def t76497 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76497_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,5,8,0,4,3] [9] [] t76497 = true := by
  decide +kernel
def t76496 : CertTree := (.conflictDup 5 7 8 10)
theorem t76496_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,5,0,9,4,3] [] [] t76496 = true := by
  decide +kernel
def t76495 : CertTree := (.conflictDup 4 6 6 8)
theorem t76495_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,5,9,0,4,3] [] [] t76495 = true := by
  decide +kernel
def t76494 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76494_ok : checkTreeNode 12 85 10 [2,0,1,9,6,8,5,0,0,4,3] [] [] t76494 = true := by
  decide +kernel
def t76493 : CertTree := (.dual 2 [(2,p 0x4c84202108)] [])
theorem t76493_ok : checkTreeNode 12 85 10 [2,9,1,0,6,8,5,0,0,4,3] [] [] t76493 = true := by
  decide +kernel
def t76492 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76492_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,5,0,0,4,3] [9] [] t76492 = true := by
  decide +kernel
def t76491 : CertTree := (.advance 0 2 t115713)
theorem t76491_ok : checkTreeNode 12 85 10 [2,8,1,0,6,0,5,0,0,4,3] [] [] t76491 = true := by
  dsimp only [t76491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115713_ok]
  decide +kernel
def t76490 : CertTree := (.conflictDup 5 7 8 10)
theorem t76490_ok : checkTreeNode 12 85 10 [2,0,1,0,0,5,8,6,9,4,3] [] [] t76490 = true := by
  decide +kernel
def t76489 : CertTree := (.conflictDup 4 6 6 8)
theorem t76489_ok : checkTreeNode 12 85 10 [2,0,1,0,9,5,8,6,0,4,3] [] [] t76489 = true := by
  decide +kernel
def t76488 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e2d2622414820a31a3082),(1111,p 0x2e5a5025271e314814a3122082),(371,p 0x14a50e1882)] [])
theorem t76488_ok : checkTreeNode 12 85 10 [2,0,1,9,0,5,8,6,0,4,3] [] [] t76488 = true := by
  decide +kernel
def t76487 : CertTree := (.dual 11 [(1,p 0x1725281a58841842082102),(1,p 0xb92940d24420c2104),(3,p 0x25291a2108)] [])
theorem t76487_ok : checkTreeNode 12 85 10 [2,9,1,0,0,5,8,6,0,4,3] [] [] t76487 = true := by
  decide +kernel
def t76486 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76486_ok : checkTreeNode 12 85 10 [2,0,1,0,0,5,8,6,0,4,3] [9] [] t76486 = true := by
  decide +kernel
def t76485 : CertTree := (.conflictDup 4 6 8 10)
theorem t76485_ok : checkTreeNode 12 85 10 [2,0,1,0,8,5,0,6,9,4,3] [] [] t76485 = true := by
  decide +kernel
def t76484 : CertTree := (.branch false t115709 [(1,t115710),(3,t115711),(8,t115712)])
theorem t76484_ok : checkTreeNode 12 85 10 [2,0,1,0,8,5,9,6,0,4,3] [] [] t76484 = true := by
  dsimp only [t76484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115709_ok,t115710_ok,t115711_ok,t115712_ok]
  decide +kernel
def t76483 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76483_ok : checkTreeNode 12 85 10 [2,0,1,9,8,5,0,6,0,4,3] [] [] t76483 = true := by
  decide +kernel
def t76482 : CertTree := (.advance 1 3 t115708)
theorem t76482_ok : checkTreeNode 12 85 10 [2,9,1,0,8,5,0,6,0,4,3] [] [] t76482 = true := by
  dsimp only [t76482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115708_ok]
  decide +kernel
def t76481 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76481_ok : checkTreeNode 12 85 10 [2,0,1,0,8,5,0,6,0,4,3] [9] [] t76481 = true := by
  decide +kernel
def t76480 : CertTree := (.advance 0 2 t115707)
theorem t76480_ok : checkTreeNode 12 85 10 [2,8,1,0,0,5,0,6,0,4,3] [] [] t76480 = true := by
  dsimp only [t76480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115707_ok]
  decide +kernel
def t76479 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76479_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,0,8,9,4,3] [] [] t76479 = true := by
  decide +kernel
def t76478 : CertTree := (.branch false t115703 [(1,t115704),(3,t115705),(8,t115706)])
theorem t76478_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,9,8,0,4,3] [] [] t76478 = true := by
  dsimp only [t76478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115703_ok,t115704_ok,t115705_ok,t115706_ok]
  decide +kernel
def t76477 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76477_ok : checkTreeNode 12 85 10 [2,0,1,9,6,5,0,8,0,4,3] [] [] t76477 = true := by
  decide +kernel
def t76476 : CertTree := (.conflictDup 0 2 4 6)
theorem t76476_ok : checkTreeNode 12 85 10 [2,9,1,0,6,5,0,8,0,4,3] [] [] t76476 = true := by
  decide +kernel
def t76475 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76475_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,0,8,0,4,3] [9] [] t76475 = true := by
  decide +kernel
def t76474 : CertTree := (.conflictDup 5 7 8 10)
theorem t76474_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,8,0,9,4,3] [] [] t76474 = true := by
  decide +kernel
def t76473 : CertTree := (.dual 10006 [(417,p 0x5cb4a05a4e2d2616929120831e3882),(1250,p 0x16948910830e1882)] [])
theorem t76473_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,8,9,0,4,3] [] [] t76473 = true := by
  decide +kernel
def t76472 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76472_ok : checkTreeNode 12 85 10 [2,0,1,9,6,5,8,0,0,4,3] [] [] t76472 = true := by
  decide +kernel
def t76471 : CertTree := (.conflictDup 0 2 4 6)
theorem t76471_ok : checkTreeNode 12 85 10 [2,9,1,0,6,5,8,0,0,4,3] [] [] t76471 = true := by
  decide +kernel
def t76470 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76470_ok : checkTreeNode 12 85 10 [2,0,1,0,6,5,8,0,0,4,3] [9] [] t76470 = true := by
  decide +kernel
def t41280 : CertTree := (.conflictDup 6 8 8 11)
theorem t41280_ok : checkTreeNode 12 85 9 [2,0,1,0,0,0,5,8,6,4,3] [] [] t41280 = true := by
  decide +kernel
def t41279 : CertTree := (.conflictDup 5 7 8 11)
theorem t41279_ok : checkTreeNode 12 85 9 [2,0,1,0,0,8,5,0,6,4,3] [] [] t41279 = true := by
  decide +kernel
def t41278 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41278_ok : checkTreeNode 12 85 9 [2,0,1,0,8,0,5,0,6,4,3] [] [] t41278 = true := by
  decide +kernel
def t41277 : CertTree := (.dual 10002 [(147,p 0x5cb41c99e39481ca3162882),(1029,p 0x5c941c89e314814a3122082),(442,p 0x4c841c79e294814a3122082)] [])
theorem t41277_ok : checkTreeNode 12 85 9 [2,0,1,8,0,0,5,0,6,4,3] [] [] t41277 = true := by
  decide +kernel
def t41276 : CertTree := (.conflictDup 0 2 8 10)
theorem t41276_ok : checkTreeNode 12 85 9 [2,8,1,0,0,0,5,0,6,4,3] [] [] t41276 = true := by
  decide +kernel
def t41275 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t41275_ok : checkTreeNode 12 85 9 [2,0,1,0,0,0,5,0,6,4,3] [8] [] t41275 = true := by
  decide +kernel
def t41274 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41274_ok : checkTreeNode 12 85 9 [2,0,1,0,0,0,5,6,8,4,3] [] [] t41274 = true := by
  decide +kernel
def t41273 : CertTree := (.dual 10002 [(455,p 0xb96940b49c5a4c44f1c83162882),(454,p 0x5cb4a0524e44b1483122082),(909,p 0x4a5234910830e1882)] [])
theorem t41273_ok : checkTreeNode 12 85 9 [2,0,1,0,0,8,5,6,0,4,3] [] [] t41273 = true := by
  decide +kernel
def t41272 : CertTree := (.branch false t76502 [(1,t76503),(3,t76504),(5,t76505),(8,t76506)])
theorem t41272_ok : checkTreeNode 12 85 9 [2,0,1,0,8,0,5,6,0,4,3] [] [] t41272 = true := by
  dsimp only [t41272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76502_ok,t76503_ok,t76504_ok,t76505_ok,t76506_ok]
  decide +kernel
def t41271 : CertTree := (.dual 50 [(2,p 0xb96940b49c9a239481ca3162882),(5,p 0xb94940949c89e294814a3122082),(1,p 0xf14a50e1882)] [])
theorem t41271_ok : checkTreeNode 12 85 9 [2,0,1,8,0,0,5,6,0,4,3] [] [] t41271 = true := by
  decide +kernel
def t41270 : CertTree := (.conflictDup 0 3 6 8)
theorem t41270_ok : checkTreeNode 12 85 9 [2,8,1,0,0,0,5,6,0,4,3] [] [] t41270 = true := by
  decide +kernel
def t41269 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41269_ok : checkTreeNode 12 85 9 [2,0,1,0,0,0,5,6,0,4,3] [8] [] t41269 = true := by
  decide +kernel
def t41268 : CertTree := (.dual 10004 [(667,p 0x5cb41c5a0c44f1c83162082),(1333,p 0x421034910830e1882)] [])
theorem t41268_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,5,0,8,4,3] [] [] t41268 = true := by
  decide +kernel
def t41267 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t41267_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,5,8,0,4,3] [] [] t41267 = true := by
  decide +kernel
def t41266 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t41266_ok : checkTreeNode 12 85 9 [2,0,1,0,8,6,5,0,0,4,3] [] [] t41266 = true := by
  decide +kernel
def t41265 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41265_ok : checkTreeNode 12 85 9 [2,0,1,8,0,6,5,0,0,4,3] [] [] t41265 = true := by
  decide +kernel
def t41264 : CertTree := (.conflictDup 0 3 5 7)
theorem t41264_ok : checkTreeNode 12 85 9 [2,8,1,0,0,6,5,0,0,4,3] [] [] t41264 = true := by
  decide +kernel
def t41263 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41263_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,5,0,0,4,3] [8] [] t41263 = true := by
  decide +kernel
def t41262 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41262_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,5,0,8,4,3] [] [] t41262 = true := by
  decide +kernel
def t41261 : CertTree := (.branch false t76497 [(1,t76498),(3,t76499),(5,t76500),(8,t76501)])
theorem t41261_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,5,8,0,4,3] [] [] t41261 = true := by
  dsimp only [t41261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76497_ok,t76498_ok,t76499_ok,t76500_ok,t76501_ok]
  decide +kernel
def t41260 : CertTree := (.branch false t76492 [(1,t76493),(3,t76494),(7,t76495),(8,t76496)])
theorem t41260_ok : checkTreeNode 12 85 9 [2,0,1,0,6,8,5,0,0,4,3] [] [] t41260 = true := by
  dsimp only [t41260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76492_ok,t76493_ok,t76494_ok,t76495_ok,t76496_ok]
  decide +kernel
def t41259 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41259_ok : checkTreeNode 12 85 9 [2,0,1,8,6,0,5,0,0,4,3] [] [] t41259 = true := by
  decide +kernel
def t41258 : CertTree := (.advance 1 3 t76491)
theorem t41258_ok : checkTreeNode 12 85 9 [2,8,1,0,6,0,5,0,0,4,3] [] [] t41258 = true := by
  dsimp only [t41258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76491_ok]
  decide +kernel
def t41257 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41257_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,5,0,0,4,3] [8] [] t41257 = true := by
  decide +kernel
def t41256 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t41256_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,0,6,8,4,3] [] [] t41256 = true := by
  decide +kernel
def t41255 : CertTree := (.branch false t76486 [(1,t76487),(3,t76488),(4,t76489),(8,t76490)])
theorem t41255_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,8,6,0,4,3] [] [] t41255 = true := by
  dsimp only [t41255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76486_ok,t76487_ok,t76488_ok,t76489_ok,t76490_ok]
  decide +kernel
def t41254 : CertTree := (.branch false t76481 [(1,t76482),(3,t76483),(6,t76484),(8,t76485)])
theorem t41254_ok : checkTreeNode 12 85 9 [2,0,1,0,8,5,0,6,0,4,3] [] [] t41254 = true := by
  dsimp only [t41254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76481_ok,t76482_ok,t76483_ok,t76484_ok,t76485_ok]
  decide +kernel
def t41253 : CertTree := (.dual 10003 [(469,p 0xb96941320e61e314818a3122082),(625,p 0xb96941320e61e314814a3122082),(469,p 0xb94941120e61e314814a3122082),(156,p 0x2239cc14a50e1882)] [])
theorem t41253_ok : checkTreeNode 12 85 9 [2,0,1,8,0,5,0,6,0,4,3] [] [] t41253 = true := by
  decide +kernel
def t41252 : CertTree := (.advance 1 3 t76480)
theorem t41252_ok : checkTreeNode 12 85 9 [2,8,1,0,0,5,0,6,0,4,3] [] [] t41252 = true := by
  dsimp only [t41252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76480_ok]
  decide +kernel
def t41251 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41251_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,0,6,0,4,3] [8] [] t41251 = true := by
  decide +kernel
def t41250 : CertTree := (.dual 10004 [(667,p 0x5cb41c5a0c44f1c83162082),(1333,p 0x421034910830e1882)] [])
theorem t41250_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,6,0,8,4,3] [] [] t41250 = true := by
  decide +kernel
def t41249 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t41249_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,6,8,0,4,3] [] [] t41249 = true := by
  decide +kernel
def t41248 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t41248_ok : checkTreeNode 12 85 9 [2,0,1,0,8,5,6,0,0,4,3] [] [] t41248 = true := by
  decide +kernel
def t41247 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41247_ok : checkTreeNode 12 85 9 [2,0,1,8,0,5,6,0,0,4,3] [] [] t41247 = true := by
  decide +kernel
def t41246 : CertTree := (.conflictDup 0 3 5 7)
theorem t41246_ok : checkTreeNode 12 85 9 [2,8,1,0,0,5,6,0,0,4,3] [] [] t41246 = true := by
  decide +kernel
def t41245 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41245_ok : checkTreeNode 12 85 9 [2,0,1,0,0,5,6,0,0,4,3] [8] [] t41245 = true := by
  decide +kernel
def t41244 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t41244_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,0,0,8,4,3] [] [] t41244 = true := by
  decide +kernel
def t41243 : CertTree := (.branch false t76475 [(1,t76476),(3,t76477),(6,t76478),(8,t76479)])
theorem t41243_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,0,8,0,4,3] [] [] t41243 = true := by
  dsimp only [t41243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76475_ok,t76476_ok,t76477_ok,t76478_ok,t76479_ok]
  decide +kernel
def t41242 : CertTree := (.branch false t76470 [(1,t76471),(3,t76472),(7,t76473),(8,t76474)])
theorem t41242_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,8,0,0,4,3] [] [] t41242 = true := by
  dsimp only [t41242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76470_ok,t76471_ok,t76472_ok,t76473_ok,t76474_ok]
  decide +kernel
def t41241 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41241_ok : checkTreeNode 12 85 9 [2,0,1,8,6,5,0,0,0,4,3] [] [] t41241 = true := by
  decide +kernel
def t41240 : CertTree := (.conflictDup 0 3 4 6)
theorem t41240_ok : checkTreeNode 12 85 9 [2,8,1,0,6,5,0,0,0,4,3] [] [] t41240 = true := by
  decide +kernel
def t41239 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41239_ok : checkTreeNode 12 85 9 [2,0,1,0,6,5,0,0,0,4,3] [8] [] t41239 = true := by
  decide +kernel
def t20367 : CertTree := (.branch false t41275 [(1,t41276),(3,t41277),(4,t41278),(5,t41279),(7,t41280)])
theorem t20367_ok : checkTreeNode 12 85 8 [2,0,1,0,0,0,5,0,6,4,3] [] [] t20367 = true := by
  dsimp only [t20367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41275_ok,t41276_ok,t41277_ok,t41278_ok,t41279_ok,t41280_ok]
  decide +kernel
def t20366 : CertTree := (.branch false t41269 [(1,t41270),(3,t41271),(4,t41272),(5,t41273),(8,t41274)])
theorem t20366_ok : checkTreeNode 12 85 8 [2,0,1,0,0,0,5,6,0,4,3] [] [] t20366 = true := by
  dsimp only [t20366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41269_ok,t41270_ok,t41271_ok,t41272_ok,t41273_ok,t41274_ok]
  decide +kernel
def t20365 : CertTree := (.branch false t41263 [(1,t41264),(3,t41265),(4,t41266),(7,t41267),(8,t41268)])
theorem t20365_ok : checkTreeNode 12 85 8 [2,0,1,0,0,6,5,0,0,4,3] [] [] t20365 = true := by
  dsimp only [t20365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41263_ok,t41264_ok,t41265_ok,t41266_ok,t41267_ok,t41268_ok]
  decide +kernel
def t20364 : CertTree := (.branch false t41257 [(1,t41258),(3,t41259),(5,t41260),(7,t41261),(8,t41262)])
theorem t20364_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,5,0,0,4,3] [] [] t20364 = true := by
  dsimp only [t20364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41257_ok,t41258_ok,t41259_ok,t41260_ok,t41261_ok,t41262_ok]
  decide +kernel
def t20363 : CertTree := (.branch false t41251 [(1,t41252),(3,t41253),(4,t41254),(6,t41255),(8,t41256)])
theorem t20363_ok : checkTreeNode 12 85 8 [2,0,1,0,0,5,0,6,0,4,3] [] [] t20363 = true := by
  dsimp only [t20363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41251_ok,t41252_ok,t41253_ok,t41254_ok,t41255_ok,t41256_ok]
  decide +kernel
def t20362 : CertTree := (.branch false t41245 [(1,t41246),(3,t41247),(4,t41248),(7,t41249),(8,t41250)])
theorem t20362_ok : checkTreeNode 12 85 8 [2,0,1,0,0,5,6,0,0,4,3] [] [] t20362 = true := by
  dsimp only [t20362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41245_ok,t41246_ok,t41247_ok,t41248_ok,t41249_ok,t41250_ok]
  decide +kernel
def t20361 : CertTree := (.branch false t41239 [(1,t41240),(3,t41241),(6,t41242),(7,t41243),(8,t41244)])
theorem t20361_ok : checkTreeNode 12 85 8 [2,0,1,0,6,5,0,0,0,4,3] [] [] t20361 = true := by
  dsimp only [t20361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41239_ok,t41240_ok,t41241_ok,t41242_ok,t41243_ok,t41244_ok]
  decide +kernel
def t9371 : CertTree := (.advance 9 11 t20367)
theorem t9371_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,5,0,6,4,3] [] [] t9371 = true := by
  dsimp only [t9371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20367_ok]
  decide +kernel
def t9370 : CertTree := (.advance 9 11 t20366)
theorem t9370_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,5,6,0,4,3] [] [] t9370 = true := by
  dsimp only [t9370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20366_ok]
  decide +kernel
def t9369 : CertTree := (.advance 9 11 t20365)
theorem t9369_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,5,0,0,4,3] [] [] t9369 = true := by
  dsimp only [t9369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20365_ok]
  decide +kernel
def t9368 : CertTree := (.advance 9 11 t20364)
theorem t9368_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,5,0,0,4,3] [] [] t9368 = true := by
  dsimp only [t9368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20364_ok]
  decide +kernel
def t9367 : CertTree := (.conflictDup 2 4 9 11)
theorem t9367_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,5,0,0,4,3] [] [] t9367 = true := by
  decide +kernel
def t9366 : CertTree := (.conflictDup 1 3 9 11)
theorem t9366_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,5,0,0,4,3] [] [] t9366 = true := by
  decide +kernel
def t9365 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t9365_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,5,0,0,4,3] [6] [] t9365 = true := by
  decide +kernel
def t9364 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t9364_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,0,6,4,3] [] [] t9364 = true := by
  decide +kernel
def t9363 : CertTree := (.advance 9 11 t20363)
theorem t9363_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,6,0,4,3] [] [] t9363 = true := by
  dsimp only [t9363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20363_ok]
  decide +kernel
def t9362 : CertTree := (.advance 9 11 t20362)
theorem t9362_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,6,0,0,4,3] [] [] t9362 = true := by
  dsimp only [t9362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20362_ok]
  decide +kernel
def t9361 : CertTree := (.advance 9 11 t20361)
theorem t9361_ok : checkTreeNode 12 85 7 [2,0,1,0,6,5,0,0,0,4,3] [] [] t9361 = true := by
  dsimp only [t9361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20361_ok]
  decide +kernel
def t9360 : CertTree := (.conflictDup 2 4 9 11)
theorem t9360_ok : checkTreeNode 12 85 7 [2,0,1,6,0,5,0,0,0,4,3] [] [] t9360 = true := by
  decide +kernel
def t9359 : CertTree := (.conflictDup 1 3 9 11)
theorem t9359_ok : checkTreeNode 12 85 7 [2,6,1,0,0,5,0,0,0,4,3] [] [] t9359 = true := by
  decide +kernel
def t9358 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t9358_ok : checkTreeNode 12 85 7 [2,0,1,0,0,5,0,0,0,4,3] [6] [] t9358 = true := by
  decide +kernel
def t3699 : CertTree := (.branch false t9365 [(1,t9366),(3,t9367),(4,t9368),(5,t9369),(7,t9370),(8,t9371)])
theorem t3699_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,5,0,0,4,3] [] [] t3699 = true := by
  dsimp only [t3699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9365_ok,t9366_ok,t9367_ok,t9368_ok,t9369_ok,t9370_ok,t9371_ok]
  decide +kernel
def t3698 : CertTree := (.branch false t9358 [(1,t9359),(3,t9360),(4,t9361),(6,t9362),(7,t9363),(8,t9364)])
theorem t3698_ok : checkTreeNode 12 85 6 [2,0,1,0,0,5,0,0,0,4,3] [] [] t3698 = true := by
  dsimp only [t3698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9358_ok,t9359_ok,t9360_ok,t9361_ok,t9362_ok,t9363_ok,t9364_ok]
  decide +kernel
end Pure12L85
