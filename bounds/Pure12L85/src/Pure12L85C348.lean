import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t141711 : CertTree := (.conflictDup 2 5 7 10)
theorem t141711_ok : checkTreeNode 12 85 12 [1,0,7,9,5,0,3,11,4,6,2] [] [] t141711 = true := by
  decide +kernel
def t141710 : CertTree := (.conflictDup 3 5 5 7)
theorem t141710_ok : checkTreeNode 12 85 12 [1,0,7,9,5,11,3,0,4,6,2] [] [] t141710 = true := by
  decide +kernel
def t141709 : CertTree := (.conflictDup 0 2 8 11)
theorem t141709_ok : checkTreeNode 12 85 12 [1,11,7,9,5,0,3,0,4,6,2] [] [] t141709 = true := by
  decide +kernel
def t141708 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t141708_ok : checkTreeNode 12 85 12 [1,0,7,9,5,0,3,0,4,6,2] [11] [] t141708 = true := by
  decide +kernel
def t141707 : CertTree := (.conflictDup 6 8 8 11)
theorem t141707_ok : checkTreeNode 12 85 12 [1,6,9,0,5,0,3,11,4,8,2] [] [] t141707 = true := by
  decide +kernel
def t141706 : CertTree := (.conflictDup 5 7 8 11)
theorem t141706_ok : checkTreeNode 12 85 12 [1,6,9,0,5,11,3,0,4,8,2] [] [] t141706 = true := by
  decide +kernel
def t141705 : CertTree := (.conflictDup 0 3 3 5)
theorem t141705_ok : checkTreeNode 12 85 12 [1,6,9,11,5,0,3,0,4,8,2] [] [] t141705 = true := by
  decide +kernel
def t141704 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141704_ok : checkTreeNode 12 85 12 [1,6,9,0,5,0,3,0,4,8,2] [11] [] t141704 = true := by
  decide +kernel
def t141703 : CertTree := (.conflictDup 6 8 8 10)
theorem t141703_ok : checkTreeNode 12 85 12 [1,7,0,5,0,6,3,11,4,10,2] [] [] t141703 = true := by
  decide +kernel
def t141702 : CertTree := (.conflictDup 3 5 8 11)
theorem t141702_ok : checkTreeNode 12 85 12 [1,7,0,5,11,6,3,0,4,10,2] [] [] t141702 = true := by
  decide +kernel
def t141701 : CertTree := (.conflictDup 2 4 8 11)
theorem t141701_ok : checkTreeNode 12 85 12 [1,7,11,5,0,6,3,0,4,10,2] [] [] t141701 = true := by
  decide +kernel
def t141700 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141700_ok : checkTreeNode 12 85 12 [1,7,0,5,0,6,3,0,4,10,2] [11] [] t141700 = true := by
  decide +kernel
def t141699 : CertTree := (.conflictDup 1 3 8 11)
theorem t141699_ok : checkTreeNode 12 85 12 [1,7,10,5,0,6,3,0,4,11,2] [] [] t141699 = true := by
  decide +kernel
def t141698 : CertTree := (.conflictDup 2 4 7 9)
theorem t141698_ok : checkTreeNode 12 85 12 [1,7,10,5,0,6,3,11,4,0,2] [] [] t141698 = true := by
  decide +kernel
def t141697 : CertTree := (.conflictDup 1 3 4 6)
theorem t141697_ok : checkTreeNode 12 85 12 [1,7,10,5,11,6,3,0,4,0,2] [] [] t141697 = true := by
  decide +kernel
def t141696 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t141696_ok : checkTreeNode 12 85 12 [1,7,10,5,0,6,3,0,4,0,2] [11] [] t141696 = true := by
  decide +kernel
def t102805 : CertTree := (.branch false t141708 [(1,t141709),(5,t141710),(7,t141711)])
theorem t102805_ok : checkTreeNode 12 85 11 [1,0,7,9,5,0,3,0,4,6,2] [] [] t102805 = true := by
  dsimp only [t102805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141708_ok,t141709_ok,t141710_ok,t141711_ok]
  decide +kernel
def t102804 : CertTree := (.branch false t141704 [(3,t141705),(5,t141706),(7,t141707)])
theorem t102804_ok : checkTreeNode 12 85 11 [1,6,9,0,5,0,3,0,4,8,2] [] [] t102804 = true := by
  dsimp only [t102804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141704_ok,t141705_ok,t141706_ok,t141707_ok]
  decide +kernel
def t102803 : CertTree := (.conflictDup 5 7 9 11)
theorem t102803_ok : checkTreeNode 12 85 11 [1,6,0,8,5,9,3,0,4,10,2] [] [] t102803 = true := by
  decide +kernel
def t102802 : CertTree := (.conflictDup 4 6 7 9)
theorem t102802_ok : checkTreeNode 12 85 11 [1,6,0,8,5,9,3,10,4,0,2] [] [] t102802 = true := by
  decide +kernel
def t102801 : CertTree := (.conflictDup 0 3 4 7)
theorem t102801_ok : checkTreeNode 12 85 11 [1,6,10,8,5,9,3,0,4,0,2] [] [] t102801 = true := by
  decide +kernel
def t102800 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102800_ok : checkTreeNode 12 85 11 [1,6,0,8,5,9,3,0,4,0,2] [10] [] t102800 = true := by
  decide +kernel
def t102799 : CertTree := (.branch false t141700 [(2,t141701),(4,t141702),(7,t141703)])
theorem t102799_ok : checkTreeNode 12 85 11 [1,7,0,5,0,6,3,0,4,10,2] [] [] t102799 = true := by
  dsimp only [t102799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141700_ok,t141701_ok,t141702_ok,t141703_ok]
  decide +kernel
def t102798 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t102798_ok : checkTreeNode 12 85 11 [1,7,0,5,0,6,3,10,4,0,2] [] [] t102798 = true := by
  decide +kernel
def t102797 : CertTree := (.dual 10006 [(541,p 0xb96a4972d071683094144a083c718838c2),(270,p 0x2e5a924c941c420c2c418820c2)] [])
theorem t102797_ok : checkTreeNode 12 85 11 [1,7,0,5,10,6,3,0,4,0,2] [] [] t102797 = true := by
  decide +kernel
def t102796 : CertTree := (.branch false t141696 [(4,t141697),(7,t141698),(9,t141699)])
theorem t102796_ok : checkTreeNode 12 85 11 [1,7,10,5,0,6,3,0,4,0,2] [] [] t102796 = true := by
  dsimp only [t102796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141696_ok,t141697_ok,t141698_ok,t141699_ok]
  decide +kernel
def t102795 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102795_ok : checkTreeNode 12 85 11 [1,7,0,5,0,6,3,0,4,0,2] [10] [] t102795 = true := by
  decide +kernel
def t102794 : CertTree := (.conflictDup 3 5 8 10)
theorem t102794_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,3,0,4,10,2] [] [] t102794 = true := by
  decide +kernel
def t102793 : CertTree := (.conflictDup 3 5 7 9)
theorem t102793_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,3,10,4,0,2] [] [] t102793 = true := by
  decide +kernel
def t102792 : CertTree := (.conflictDup 0 3 4 6)
theorem t102792_ok : checkTreeNode 12 85 11 [1,6,10,5,9,8,3,0,4,0,2] [] [] t102792 = true := by
  decide +kernel
def t102791 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102791_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,3,0,4,0,2] [10] [] t102791 = true := by
  decide +kernel
def t102790 : CertTree := (.conflictDup 5 7 9 11)
theorem t102790_ok : checkTreeNode 12 85 11 [1,6,0,5,8,9,3,0,4,10,2] [] [] t102790 = true := by
  decide +kernel
def t102789 : CertTree := (.conflictDup 4 6 6 9)
theorem t102789_ok : checkTreeNode 12 85 11 [1,6,0,5,8,9,3,10,4,0,2] [] [] t102789 = true := by
  decide +kernel
def t102788 : CertTree := (.conflictDup 0 3 4 6)
theorem t102788_ok : checkTreeNode 12 85 11 [1,6,10,5,8,9,3,0,4,0,2] [] [] t102788 = true := by
  decide +kernel
def t102787 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102787_ok : checkTreeNode 12 85 11 [1,6,0,5,8,9,3,0,4,0,2] [10] [] t102787 = true := by
  decide +kernel
def t64894 : CertTree := (.conflictDup 6 8 8 11)
theorem t64894_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,9,4,6,2] [] [] t64894 = true := by
  decide +kernel
def t64893 : CertTree := (.conflictDup 5 7 8 11)
theorem t64893_ok : checkTreeNode 12 85 10 [1,0,7,0,5,9,3,0,4,6,2] [] [] t64893 = true := by
  decide +kernel
def t64892 : CertTree := (.advance 8 10 t102805)
theorem t64892_ok : checkTreeNode 12 85 10 [1,0,7,9,5,0,3,0,4,6,2] [] [] t64892 = true := by
  dsimp only [t64892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102805_ok]
  decide +kernel
def t64891 : CertTree := (.conflictDup 0 2 8 10)
theorem t64891_ok : checkTreeNode 12 85 10 [1,9,7,0,5,0,3,0,4,6,2] [] [] t64891 = true := by
  decide +kernel
def t64890 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64890_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,0,4,6,2] [9] [] t64890 = true := by
  decide +kernel
def t64889 : CertTree := (.conflictDup 3 5 9 11)
theorem t64889_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,3,0,4,9,2] [] [] t64889 = true := by
  decide +kernel
def t64888 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t64888_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,3,9,4,0,2] [] [] t64888 = true := by
  decide +kernel
def t64887 : CertTree := (.dual 33 [(1,p 0xb96a4972d0716830a4144a083c718838c2),(1,p 0xb96a4972d071683094144a083c718838c2),(3,p 0x5cb52418c6)] [])
theorem t64887_ok : checkTreeNode 12 85 10 [1,7,0,6,5,9,3,0,4,0,2] [] [] t64887 = true := by
  decide +kernel
def t64886 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64886_ok : checkTreeNode 12 85 10 [1,7,9,6,5,0,3,0,4,0,2] [] [] t64886 = true := by
  decide +kernel
def t64885 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64885_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,3,0,4,0,2] [9] [] t64885 = true := by
  decide +kernel
def t64884 : CertTree := (.conflictDup 1 3 8 10)
theorem t64884_ok : checkTreeNode 12 85 10 [1,7,6,0,5,0,3,0,4,9,2] [] [] t64884 = true := by
  decide +kernel
def t64883 : CertTree := (.conflictDup 1 3 7 9)
theorem t64883_ok : checkTreeNode 12 85 10 [1,7,6,0,5,0,3,9,4,0,2] [] [] t64883 = true := by
  decide +kernel
def t64882 : CertTree := (.conflictDup 0 3 4 6)
theorem t64882_ok : checkTreeNode 12 85 10 [1,7,6,0,5,9,3,0,4,0,2] [] [] t64882 = true := by
  decide +kernel
def t64881 : CertTree := (.conflictDup 0 3 3 5)
theorem t64881_ok : checkTreeNode 12 85 10 [1,7,6,9,5,0,3,0,4,0,2] [] [] t64881 = true := by
  decide +kernel
def t64880 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64880_ok : checkTreeNode 12 85 10 [1,7,6,0,5,0,3,0,4,0,2] [9] [] t64880 = true := by
  decide +kernel
def t64879 : CertTree := (.conflictDup 6 8 8 10)
theorem t64879_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,3,9,4,8,2] [] [] t64879 = true := by
  decide +kernel
def t64878 : CertTree := (.conflictDup 4 6 8 11)
theorem t64878_ok : checkTreeNode 12 85 10 [1,6,0,0,5,9,3,0,4,8,2] [] [] t64878 = true := by
  decide +kernel
def t64877 : CertTree := (.conflictDup 3 5 8 11)
theorem t64877_ok : checkTreeNode 12 85 10 [1,6,0,9,5,0,3,0,4,8,2] [] [] t64877 = true := by
  decide +kernel
def t64876 : CertTree := (.advance 9 11 t102804)
theorem t64876_ok : checkTreeNode 12 85 10 [1,6,9,0,5,0,3,0,4,8,2] [] [] t64876 = true := by
  dsimp only [t64876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102804_ok]
  decide +kernel
def t64875 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t64875_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,3,0,4,8,2] [9] [] t64875 = true := by
  decide +kernel
def t64874 : CertTree := (.conflictDup 5 7 9 11)
theorem t64874_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,3,0,4,9,2] [] [] t64874 = true := by
  decide +kernel
def t64873 : CertTree := (.conflictDup 4 6 7 9)
theorem t64873_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,3,9,4,0,2] [] [] t64873 = true := by
  decide +kernel
def t64872 : CertTree := (.dual 33 [(1,p 0xb96a4972d0716830a4144a083c718838c2),(1,p 0xb96a4972d071683094144a083c718838c2),(3,p 0x5cb52418c6)] [])
theorem t64872_ok : checkTreeNode 12 85 10 [1,6,0,9,5,8,3,0,4,0,2] [] [] t64872 = true := by
  decide +kernel
def t64871 : CertTree := (.conflictDup 0 3 4 7)
theorem t64871_ok : checkTreeNode 12 85 10 [1,6,9,0,5,8,3,0,4,0,2] [] [] t64871 = true := by
  decide +kernel
def t64870 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64870_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,3,0,4,0,2] [9] [] t64870 = true := by
  decide +kernel
def t64869 : CertTree := (.conflictDup 3 5 8 10)
theorem t64869_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,3,0,4,9,2] [] [] t64869 = true := by
  decide +kernel
def t64868 : CertTree := (.conflictDup 3 5 7 9)
theorem t64868_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,3,9,4,0,2] [] [] t64868 = true := by
  decide +kernel
def t64867 : CertTree := (.branch false t102800 [(2,t102801),(7,t102802),(9,t102803)])
theorem t64867_ok : checkTreeNode 12 85 10 [1,6,0,8,5,9,3,0,4,0,2] [] [] t64867 = true := by
  dsimp only [t64867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102800_ok,t102801_ok,t102802_ok,t102803_ok]
  decide +kernel
def t64866 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64866_ok : checkTreeNode 12 85 10 [1,6,9,8,5,0,3,0,4,0,2] [] [] t64866 = true := by
  decide +kernel
def t64865 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64865_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,3,0,4,0,2] [9] [] t64865 = true := by
  decide +kernel
def t64864 : CertTree := (.conflictDup 0 3 8 11)
theorem t64864_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,3,0,4,9,2] [] [] t64864 = true := by
  decide +kernel
def t64863 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t64863_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,3,9,4,0,2] [] [] t64863 = true := by
  decide +kernel
def t64862 : CertTree := (.conflictDup 1 3 4 6)
theorem t64862_ok : checkTreeNode 12 85 10 [1,6,8,0,5,9,3,0,4,0,2] [] [] t64862 = true := by
  decide +kernel
def t64861 : CertTree := (.conflictDup 1 3 3 5)
theorem t64861_ok : checkTreeNode 12 85 10 [1,6,8,9,5,0,3,0,4,0,2] [] [] t64861 = true := by
  decide +kernel
def t64860 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64860_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,3,0,4,0,2] [9] [] t64860 = true := by
  decide +kernel
def t64859 : CertTree := (.branch false t102795 [(2,t102796),(4,t102797),(7,t102798),(9,t102799)])
theorem t64859_ok : checkTreeNode 12 85 10 [1,7,0,5,0,6,3,0,4,0,2] [] [] t64859 = true := by
  dsimp only [t64859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102795_ok,t102796_ok,t102797_ok,t102798_ok,t102799_ok]
  decide +kernel
def t64858 : CertTree := (.conflictDup 3 5 9 11)
theorem t64858_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,3,0,4,9,2] [] [] t64858 = true := by
  decide +kernel
def t64857 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t64857_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,3,9,4,0,2] [] [] t64857 = true := by
  decide +kernel
def t64856 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t64856_ok : checkTreeNode 12 85 10 [1,7,0,5,6,9,3,0,4,0,2] [] [] t64856 = true := by
  decide +kernel
def t64855 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64855_ok : checkTreeNode 12 85 10 [1,7,9,5,6,0,3,0,4,0,2] [] [] t64855 = true := by
  decide +kernel
def t64854 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64854_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,3,0,4,0,2] [9] [] t64854 = true := by
  decide +kernel
def t64853 : CertTree := (.conflictDup 6 8 8 10)
theorem t64853_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,3,9,4,8,2] [] [] t64853 = true := by
  decide +kernel
def t64852 : CertTree := (.conflictDup 5 7 8 10)
theorem t64852_ok : checkTreeNode 12 85 10 [1,6,0,5,0,9,3,0,4,8,2] [] [] t64852 = true := by
  decide +kernel
def t64851 : CertTree := (.conflictDup 3 5 8 11)
theorem t64851_ok : checkTreeNode 12 85 10 [1,6,0,5,9,0,3,0,4,8,2] [] [] t64851 = true := by
  decide +kernel
def t64850 : CertTree := (.conflictDup 2 4 8 11)
theorem t64850_ok : checkTreeNode 12 85 10 [1,6,9,5,0,0,3,0,4,8,2] [] [] t64850 = true := by
  decide +kernel
def t64849 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64849_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,3,0,4,8,2] [9] [] t64849 = true := by
  decide +kernel
def t64848 : CertTree := (.conflictDup 5 7 9 11)
theorem t64848_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,3,0,4,9,2] [] [] t64848 = true := by
  decide +kernel
def t64847 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t64847_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,3,9,4,0,2] [] [] t64847 = true := by
  decide +kernel
def t64846 : CertTree := (.branch false t102791 [(2,t102792),(7,t102793),(9,t102794)])
theorem t64846_ok : checkTreeNode 12 85 10 [1,6,0,5,9,8,3,0,4,0,2] [] [] t64846 = true := by
  dsimp only [t64846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102791_ok,t102792_ok,t102793_ok,t102794_ok]
  decide +kernel
def t64845 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64845_ok : checkTreeNode 12 85 10 [1,6,9,5,0,8,3,0,4,0,2] [] [] t64845 = true := by
  decide +kernel
def t64844 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64844_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,3,0,4,0,2] [9] [] t64844 = true := by
  decide +kernel
def t64843 : CertTree := (.conflictDup 3 5 8 10)
theorem t64843_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,3,0,4,9,2] [] [] t64843 = true := by
  decide +kernel
def t64842 : CertTree := (.conflictDup 3 5 7 9)
theorem t64842_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,3,9,4,0,2] [] [] t64842 = true := by
  decide +kernel
def t64841 : CertTree := (.branch false t102787 [(2,t102788),(7,t102789),(9,t102790)])
theorem t64841_ok : checkTreeNode 12 85 10 [1,6,0,5,8,9,3,0,4,0,2] [] [] t64841 = true := by
  dsimp only [t64841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102787_ok,t102788_ok,t102789_ok,t102790_ok]
  decide +kernel
def t64840 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64840_ok : checkTreeNode 12 85 10 [1,6,9,5,8,0,3,0,4,0,2] [] [] t64840 = true := by
  decide +kernel
def t64839 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64839_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,3,0,4,0,2] [9] [] t64839 = true := by
  decide +kernel
def t34750 : CertTree := (.branch false t64890 [(1,t64891),(3,t64892),(5,t64893),(7,t64894)])
theorem t34750_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,3,0,4,6,2] [] [] t34750 = true := by
  dsimp only [t34750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64890_ok,t64891_ok,t64892_ok,t64893_ok,t64894_ok]
  decide +kernel
def t34749 : CertTree := (.branch false t64885 [(2,t64886),(5,t64887),(7,t64888),(9,t64889)])
theorem t34749_ok : checkTreeNode 12 85 9 [1,7,0,6,5,0,3,0,4,0,2] [] [] t34749 = true := by
  dsimp only [t34749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64885_ok,t64886_ok,t64887_ok,t64888_ok,t64889_ok]
  decide +kernel
def t34748 : CertTree := (.conflictDup 6 8 8 10)
theorem t34748_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,3,8,4,7,2] [] [] t34748 = true := by
  decide +kernel
def t34747 : CertTree := (.conflictDup 4 6 8 11)
theorem t34747_ok : checkTreeNode 12 85 9 [1,0,6,0,5,8,3,0,4,7,2] [] [] t34747 = true := by
  decide +kernel
def t34746 : CertTree := (.conflictDup 3 5 8 11)
theorem t34746_ok : checkTreeNode 12 85 9 [1,0,6,8,5,0,3,0,4,7,2] [] [] t34746 = true := by
  decide +kernel
def t34745 : CertTree := (.conflictDup 0 2 9 11)
theorem t34745_ok : checkTreeNode 12 85 9 [1,8,6,0,5,0,3,0,4,7,2] [] [] t34745 = true := by
  decide +kernel
def t34744 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34744_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,3,0,4,7,2] [8] [] t34744 = true := by
  decide +kernel
def t34743 : CertTree := (.branch false t64880 [(3,t64881),(5,t64882),(7,t64883),(9,t64884)])
theorem t34743_ok : checkTreeNode 12 85 9 [1,7,6,0,5,0,3,0,4,0,2] [] [] t34743 = true := by
  dsimp only [t34743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64880_ok,t64881_ok,t64882_ok,t64883_ok,t64884_ok]
  decide +kernel
def t34742 : CertTree := (.branch false t64875 [(2,t64876),(3,t64877),(5,t64878),(7,t64879)])
theorem t34742_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,3,0,4,8,2] [] [] t34742 = true := by
  dsimp only [t34742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64875_ok,t64876_ok,t64877_ok,t64878_ok,t64879_ok]
  decide +kernel
def t34741 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cb92629134518828c2),(131,p 0x172d4916a40b51c992628f34518828c2),(307,p 0x172d4916a40b51c990628f34518828c2),(88,p 0x172d4916a40b51c990628f2c418820c2),(132,p 0x172d4916a40b51c990628d2c418820c2),(350,p 0x172d4916a40b51c88e628b2c418820c2),(132,p 0x172d4916a40b51c88e628b24318818c2)] [])
theorem t34741_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,3,8,4,0,2] [] [] t34741 = true := by
  decide +kernel
def t34740 : CertTree := (.branch false t64870 [(2,t64871),(3,t64872),(7,t64873),(9,t64874)])
theorem t34740_ok : checkTreeNode 12 85 9 [1,6,0,0,5,8,3,0,4,0,2] [] [] t34740 = true := by
  dsimp only [t34740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64870_ok,t64871_ok,t64872_ok,t64873_ok,t64874_ok]
  decide +kernel
def t34739 : CertTree := (.branch false t64865 [(2,t64866),(5,t64867),(7,t64868),(9,t64869)])
theorem t34739_ok : checkTreeNode 12 85 9 [1,6,0,8,5,0,3,0,4,0,2] [] [] t34739 = true := by
  dsimp only [t34739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64865_ok,t64866_ok,t64867_ok,t64868_ok,t64869_ok]
  decide +kernel
def t34738 : CertTree := (.branch false t64860 [(3,t64861),(5,t64862),(7,t64863),(9,t64864)])
theorem t34738_ok : checkTreeNode 12 85 9 [1,6,8,0,5,0,3,0,4,0,2] [] [] t34738 = true := by
  dsimp only [t34738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64860_ok,t64861_ok,t64862_ok,t64863_ok,t64864_ok]
  decide +kernel
def t34737 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t34737_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,3,0,4,0,2] [8] [] t34737 = true := by
  decide +kernel
def t34736 : CertTree := (.conflictDup 2 4 8 10)
theorem t34736_ok : checkTreeNode 12 85 9 [1,0,7,5,0,6,3,0,4,8,2] [] [] t34736 = true := by
  decide +kernel
def t34735 : CertTree := (.conflictDup 2 4 7 9)
theorem t34735_ok : checkTreeNode 12 85 9 [1,0,7,5,0,6,3,8,4,0,2] [] [] t34735 = true := by
  decide +kernel
def t34734 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t34734_ok : checkTreeNode 12 85 9 [1,0,7,5,8,6,3,0,4,0,2] [] [] t34734 = true := by
  decide +kernel
def t34733 : CertTree := (.conflictDup 0 2 5 7)
theorem t34733_ok : checkTreeNode 12 85 9 [1,8,7,5,0,6,3,0,4,0,2] [] [] t34733 = true := by
  decide +kernel
def t34732 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34732_ok : checkTreeNode 12 85 9 [1,0,7,5,0,6,3,0,4,0,2] [8] [] t34732 = true := by
  decide +kernel
def t34731 : CertTree := (.advance 5 7 t64859)
theorem t34731_ok : checkTreeNode 12 85 9 [1,7,0,5,0,6,3,0,4,0,2] [] [] t34731 = true := by
  dsimp only [t34731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64859_ok]
  decide +kernel
def t34730 : CertTree := (.branch false t64854 [(2,t64855),(5,t64856),(7,t64857),(9,t64858)])
theorem t34730_ok : checkTreeNode 12 85 9 [1,7,0,5,6,0,3,0,4,0,2] [] [] t34730 = true := by
  dsimp only [t34730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64854_ok,t64855_ok,t64856_ok,t64857_ok,t64858_ok]
  decide +kernel
def t34729 : CertTree := (.conflictDup 5 7 9 11)
theorem t34729_ok : checkTreeNode 12 85 9 [1,0,6,5,0,7,3,0,4,8,2] [] [] t34729 = true := by
  decide +kernel
def t34728 : CertTree := (.conflictDup 2 4 6 8)
theorem t34728_ok : checkTreeNode 12 85 9 [1,0,6,5,0,7,3,8,4,0,2] [] [] t34728 = true := by
  decide +kernel
def t34727 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t34727_ok : checkTreeNode 12 85 9 [1,0,6,5,8,7,3,0,4,0,2] [] [] t34727 = true := by
  decide +kernel
def t34726 : CertTree := (.dual 40 [(2,p 0xb96a493250710830f18a40a51852882942),(7,p 0xb96a49325071a2948),(1,p 0xb96a49121071a2948)] [])
theorem t34726_ok : checkTreeNode 12 85 9 [1,8,6,5,0,7,3,0,4,0,2] [] [] t34726 = true := by
  decide +kernel
def t34725 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34725_ok : checkTreeNode 12 85 9 [1,0,6,5,0,7,3,0,4,0,2] [8] [] t34725 = true := by
  decide +kernel
def t34724 : CertTree := (.branch false t64849 [(2,t64850),(4,t64851),(5,t64852),(7,t64853)])
theorem t34724_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,3,0,4,8,2] [] [] t34724 = true := by
  dsimp only [t34724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64849_ok,t64850_ok,t64851_ok,t64852_ok,t64853_ok]
  decide +kernel
def t34723 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cba6414834518828c2),(131,p 0x172d4916a40b51c9a6394834518828c2),(307,p 0x172d4916a40b51c9a2394834518828c2),(88,p 0x172d4916a40b51c9a239482c418820c2),(132,p 0x172d4916a40b51c9a231482c418820c2),(350,p 0x172d4916a40b51c89e29482c418820c2),(132,p 0x172d4916a40b51c89e294824318818c2)] [])
theorem t34723_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,3,8,4,0,2] [] [] t34723 = true := by
  decide +kernel
def t34722 : CertTree := (.branch false t64844 [(2,t64845),(4,t64846),(7,t64847),(9,t64848)])
theorem t34722_ok : checkTreeNode 12 85 9 [1,6,0,5,0,8,3,0,4,0,2] [] [] t34722 = true := by
  dsimp only [t34722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64844_ok,t64845_ok,t64846_ok,t64847_ok,t64848_ok]
  decide +kernel
def t34721 : CertTree := (.branch false t64839 [(2,t64840),(5,t64841),(7,t64842),(9,t64843)])
theorem t34721_ok : checkTreeNode 12 85 9 [1,6,0,5,8,0,3,0,4,0,2] [] [] t34721 = true := by
  dsimp only [t34721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64839_ok,t64840_ok,t64841_ok,t64842_ok,t64843_ok]
  decide +kernel
def t34720 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34720_ok : checkTreeNode 12 85 9 [1,6,8,5,0,0,3,0,4,0,2] [] [] t34720 = true := by
  decide +kernel
def t34719 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t34719_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,3,0,4,0,2] [8] [] t34719 = true := by
  decide +kernel
def t17597 : CertTree := (.conflictDup 6 8 8 10)
theorem t17597_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,7,4,6,2] [] [] t17597 = true := by
  decide +kernel
def t17596 : CertTree := (.conflictDup 4 6 8 11)
theorem t17596_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,3,0,4,6,2] [] [] t17596 = true := by
  decide +kernel
def t17595 : CertTree := (.conflictDup 3 5 8 11)
theorem t17595_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,3,0,4,6,2] [] [] t17595 = true := by
  decide +kernel
def t17594 : CertTree := (.advance 9 11 t34750)
theorem t17594_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,3,0,4,6,2] [] [] t17594 = true := by
  dsimp only [t17594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34750_ok]
  decide +kernel
def t17593 : CertTree := (.conflictDup 0 2 9 11)
theorem t17593_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,3,0,4,6,2] [] [] t17593 = true := by
  decide +kernel
def t17592 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t17592_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,0,4,6,2] [7] [] t17592 = true := by
  decide +kernel
def t17591 : CertTree := (.conflictDup 3 5 8 10)
theorem t17591_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,3,0,4,7,2] [] [] t17591 = true := by
  decide +kernel
def t17590 : CertTree := (.conflictDup 3 5 7 9)
theorem t17590_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,3,7,4,0,2] [] [] t17590 = true := by
  decide +kernel
def t17589 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17589_ok : checkTreeNode 12 85 8 [1,0,0,6,5,7,3,0,4,0,2] [] [] t17589 = true := by
  decide +kernel
def t17588 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t17588_ok : checkTreeNode 12 85 8 [1,0,7,6,5,0,3,0,4,0,2] [] [] t17588 = true := by
  decide +kernel
def t17587 : CertTree := (.advance 0 2 t34749)
theorem t17587_ok : checkTreeNode 12 85 8 [1,7,0,6,5,0,3,0,4,0,2] [] [] t17587 = true := by
  dsimp only [t17587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34749_ok]
  decide +kernel
def t17586 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t17586_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,3,0,4,0,2] [7] [] t17586 = true := by
  decide +kernel
def t17585 : CertTree := (.branch false t34744 [(1,t34745),(3,t34746),(5,t34747),(7,t34748)])
theorem t17585_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,3,0,4,7,2] [] [] t17585 = true := by
  dsimp only [t17585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34744_ok,t34745_ok,t34746_ok,t34747_ok,t34748_ok]
  decide +kernel
def t17584 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17584_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,3,7,4,0,2] [] [] t17584 = true := by
  decide +kernel
def t17583 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17583_ok : checkTreeNode 12 85 8 [1,0,6,0,5,7,3,0,4,0,2] [] [] t17583 = true := by
  decide +kernel
def t17582 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t17582_ok : checkTreeNode 12 85 8 [1,0,6,7,5,0,3,0,4,0,2] [] [] t17582 = true := by
  decide +kernel
def t17581 : CertTree := (.advance 0 2 t34743)
theorem t17581_ok : checkTreeNode 12 85 8 [1,7,6,0,5,0,3,0,4,0,2] [] [] t17581 = true := by
  dsimp only [t17581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34743_ok]
  decide +kernel
def t17580 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t17580_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,3,0,4,0,2] [7] [] t17580 = true := by
  decide +kernel
def t17579 : CertTree := (.branch false t34737 [(2,t34738),(3,t34739),(5,t34740),(7,t34741),(9,t34742)])
theorem t17579_ok : checkTreeNode 12 85 8 [1,6,0,0,5,0,3,0,4,0,2] [] [] t17579 = true := by
  dsimp only [t17579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34737_ok,t34738_ok,t34739_ok,t34740_ok,t34741_ok,t34742_ok]
  decide +kernel
def t17578 : CertTree := (.conflictDup 6 8 8 10)
theorem t17578_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,7,4,6,2] [] [] t17578 = true := by
  decide +kernel
def t17577 : CertTree := (.conflictDup 5 7 8 10)
theorem t17577_ok : checkTreeNode 12 85 8 [1,0,0,5,0,7,3,0,4,6,2] [] [] t17577 = true := by
  decide +kernel
def t17576 : CertTree := (.conflictDup 3 5 8 11)
theorem t17576_ok : checkTreeNode 12 85 8 [1,0,0,5,7,0,3,0,4,6,2] [] [] t17576 = true := by
  decide +kernel
def t17575 : CertTree := (.conflictDup 2 4 8 11)
theorem t17575_ok : checkTreeNode 12 85 8 [1,0,7,5,0,0,3,0,4,6,2] [] [] t17575 = true := by
  decide +kernel
def t17574 : CertTree := (.conflictDup 0 2 9 11)
theorem t17574_ok : checkTreeNode 12 85 8 [1,7,0,5,0,0,3,0,4,6,2] [] [] t17574 = true := by
  decide +kernel
def t17573 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t17573_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,0,4,6,2] [7] [] t17573 = true := by
  decide +kernel
def t17572 : CertTree := (.conflictDup 5 7 9 11)
theorem t17572_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,3,0,4,7,2] [] [] t17572 = true := by
  decide +kernel
def t17571 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17571_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,3,7,4,0,2] [] [] t17571 = true := by
  decide +kernel
def t17570 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17570_ok : checkTreeNode 12 85 8 [1,0,0,5,7,6,3,0,4,0,2] [] [] t17570 = true := by
  decide +kernel
def t17569 : CertTree := (.branch false t34732 [(1,t34733),(4,t34734),(7,t34735),(9,t34736)])
theorem t17569_ok : checkTreeNode 12 85 8 [1,0,7,5,0,6,3,0,4,0,2] [] [] t17569 = true := by
  dsimp only [t17569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34732_ok,t34733_ok,t34734_ok,t34735_ok,t34736_ok]
  decide +kernel
def t17568 : CertTree := (.advance 0 2 t34731)
theorem t17568_ok : checkTreeNode 12 85 8 [1,7,0,5,0,6,3,0,4,0,2] [] [] t17568 = true := by
  dsimp only [t17568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34731_ok]
  decide +kernel
def t17567 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17567_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,3,0,4,0,2] [7] [] t17567 = true := by
  decide +kernel
def t17566 : CertTree := (.conflictDup 3 5 8 10)
theorem t17566_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,3,0,4,7,2] [] [] t17566 = true := by
  decide +kernel
def t17565 : CertTree := (.conflictDup 3 5 7 9)
theorem t17565_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,3,7,4,0,2] [] [] t17565 = true := by
  decide +kernel
def t17564 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17564_ok : checkTreeNode 12 85 8 [1,0,0,5,6,7,3,0,4,0,2] [] [] t17564 = true := by
  decide +kernel
def t17563 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t17563_ok : checkTreeNode 12 85 8 [1,0,7,5,6,0,3,0,4,0,2] [] [] t17563 = true := by
  decide +kernel
def t17562 : CertTree := (.advance 0 2 t34730)
theorem t17562_ok : checkTreeNode 12 85 8 [1,7,0,5,6,0,3,0,4,0,2] [] [] t17562 = true := by
  dsimp only [t17562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34730_ok]
  decide +kernel
def t17561 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t17561_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,3,0,4,0,2] [7] [] t17561 = true := by
  decide +kernel
def t17560 : CertTree := (.conflictDup 2 4 8 10)
theorem t17560_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,3,0,4,7,2] [] [] t17560 = true := by
  decide +kernel
def t17559 : CertTree := (.conflictDup 2 4 7 9)
theorem t17559_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,3,7,4,0,2] [] [] t17559 = true := by
  decide +kernel
def t17558 : CertTree := (.branch false t34725 [(1,t34726),(4,t34727),(7,t34728),(9,t34729)])
theorem t17558_ok : checkTreeNode 12 85 8 [1,0,6,5,0,7,3,0,4,0,2] [] [] t17558 = true := by
  dsimp only [t17558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34725_ok,t34726_ok,t34727_ok,t34728_ok,t34729_ok]
  decide +kernel
def t17557 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t17557_ok : checkTreeNode 12 85 8 [1,0,6,5,7,0,3,0,4,0,2] [] [] t17557 = true := by
  decide +kernel
def t17556 : CertTree := (.dual 10001 [(714,p 0x5cb524b9283913c62902946),(715,p 0x5cb52499283913c52902946),(714,p 0x2e5a9244841c79a2948)] [])
theorem t17556_ok : checkTreeNode 12 85 8 [1,7,6,5,0,0,3,0,4,0,2] [] [] t17556 = true := by
  decide +kernel
def t17555 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t17555_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,3,0,4,0,2] [7] [] t17555 = true := by
  decide +kernel
def t17554 : CertTree := (.branch false t34719 [(2,t34720),(4,t34721),(5,t34722),(7,t34723),(9,t34724)])
theorem t17554_ok : checkTreeNode 12 85 8 [1,6,0,5,0,0,3,0,4,0,2] [] [] t17554 = true := by
  dsimp only [t17554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34719_ok,t34720_ok,t34721_ok,t34722_ok,t34723_ok,t34724_ok]
  decide +kernel
def t8216 : CertTree := (.branch false t17592 [(1,t17593),(2,t17594),(3,t17595),(5,t17596),(7,t17597)])
theorem t8216_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,3,0,4,6,2] [] [] t8216 = true := by
  dsimp only [t8216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17592_ok,t17593_ok,t17594_ok,t17595_ok,t17596_ok,t17597_ok]
  decide +kernel
def t8215 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39320c51e6962882),(181,p 0x2e5a922d4816a39320c5165962882),(115,p 0x2e5a922d4816a39320c5165922082),(181,p 0x2e5a922d4816a39120c5165922082),(148,p 0x5a9420c61248e1882),(148,p 0x5a9420c61238e1882),(543,p 0xb528318c10840a1082),(148,p 0x5a9418c60a1082)] [])
theorem t8215_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,3,6,4,0,2] [] [] t8215 = true := by
  decide +kernel
def t8214 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8214_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,3,0,4,0,2] [] [] t8214 = true := by
  decide +kernel
def t8213 : CertTree := (.branch false t17586 [(1,t17587),(2,t17588),(5,t17589),(7,t17590),(9,t17591)])
theorem t8213_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,3,0,4,0,2] [] [] t8213 = true := by
  dsimp only [t8213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17586_ok,t17587_ok,t17588_ok,t17589_ok,t17590_ok,t17591_ok]
  decide +kernel
def t8212 : CertTree := (.branch false t17580 [(1,t17581),(3,t17582),(5,t17583),(7,t17584),(9,t17585)])
theorem t8212_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,3,0,4,0,2] [] [] t8212 = true := by
  dsimp only [t8212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17580_ok,t17581_ok,t17582_ok,t17583_ok,t17584_ok,t17585_ok]
  decide +kernel
def t8211 : CertTree := (.advance 0 2 t17579)
theorem t8211_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,3,0,4,0,2] [] [] t8211 = true := by
  dsimp only [t8211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17579_ok]
  decide +kernel
def t8210 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t8210_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,3,0,4,0,2] [6] [] t8210 = true := by
  decide +kernel
def t8209 : CertTree := (.branch false t17573 [(1,t17574),(2,t17575),(4,t17576),(5,t17577),(7,t17578)])
theorem t8209_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,3,0,4,6,2] [] [] t8209 = true := by
  dsimp only [t8209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17573_ok,t17574_ok,t17575_ok,t17576_ok,t17577_ok,t17578_ok]
  decide +kernel
def t8208 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t8208_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,3,6,4,0,2] [] [] t8208 = true := by
  decide +kernel
def t8207 : CertTree := (.branch false t17567 [(1,t17568),(2,t17569),(4,t17570),(7,t17571),(9,t17572)])
theorem t8207_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,3,0,4,0,2] [] [] t8207 = true := by
  dsimp only [t8207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17567_ok,t17568_ok,t17569_ok,t17570_ok,t17571_ok,t17572_ok]
  decide +kernel
def t8206 : CertTree := (.branch false t17561 [(1,t17562),(2,t17563),(5,t17564),(7,t17565),(9,t17566)])
theorem t8206_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,3,0,4,0,2] [] [] t8206 = true := by
  dsimp only [t8206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17561_ok,t17562_ok,t17563_ok,t17564_ok,t17565_ok,t17566_ok]
  decide +kernel
def t8205 : CertTree := (.branch false t17555 [(1,t17556),(4,t17557),(5,t17558),(7,t17559),(9,t17560)])
theorem t8205_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,3,0,4,0,2] [] [] t8205 = true := by
  dsimp only [t8205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17555_ok,t17556_ok,t17557_ok,t17558_ok,t17559_ok,t17560_ok]
  decide +kernel
def t8204 : CertTree := (.advance 0 2 t17554)
theorem t8204_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,3,0,4,0,2] [] [] t8204 = true := by
  dsimp only [t8204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17554_ok]
  decide +kernel
def t8203 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t8203_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,3,0,4,0,2] [6] [] t8203 = true := by
  decide +kernel
def t3112 : CertTree := (.branch false t8210 [(1,t8211),(2,t8212),(3,t8213),(5,t8214),(7,t8215),(9,t8216)])
theorem t3112_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,3,0,4,0,2] [] [] t3112 = true := by
  dsimp only [t3112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8210_ok,t8211_ok,t8212_ok,t8213_ok,t8214_ok,t8215_ok,t8216_ok]
  decide +kernel
def t3111 : CertTree := (.branch false t8203 [(1,t8204),(2,t8205),(4,t8206),(5,t8207),(7,t8208),(9,t8209)])
theorem t3111_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,3,0,4,0,2] [] [] t3111 = true := by
  dsimp only [t3111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8203_ok,t8204_ok,t8205_ok,t8206_ok,t8207_ok,t8208_ok,t8209_ok]
  decide +kernel
end Pure12L85
