import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210825 : CertTree := (.conflictDup 0 3 8 11)
theorem t210825_ok : checkTreeNode 12 85 17 [2,1,16,11,7,6,8,12,10,5,4] [] [] t210825 = true := by
  decide +kernel
def t210824 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210824_ok : checkTreeNode 12 85 17 [2,1,0,11,7,6,8,12,10,5,4] [16] [] t210824 = true := by
  decide +kernel
def t209963 : CertTree := (.branch false t210824 [(2,t210825)])
theorem t209963_ok : checkTreeNode 12 85 16 [2,1,0,11,7,6,8,12,10,5,4] [] [] t209963 = true := by
  dsimp only [t209963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210824_ok,t210825_ok]
  decide +kernel
def t209962 : CertTree := (.conflictDup 1 3 8 11)
theorem t209962_ok : checkTreeNode 12 85 16 [2,1,15,8,6,13,11,10,7,5,4] [] [] t209962 = true := by
  decide +kernel
def t209961 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209961_ok : checkTreeNode 12 85 16 [2,1,0,8,6,13,11,10,7,5,4] [15] [] t209961 = true := by
  decide +kernel
def t207110 : CertTree := (.advance 8 10 t209963)
theorem t207110_ok : checkTreeNode 12 85 15 [2,1,0,11,7,6,8,12,10,5,4] [] [] t207110 = true := by
  dsimp only [t207110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209963_ok]
  decide +kernel
def t207109 : CertTree := (.branch false t209961 [(2,t209962)])
theorem t207109_ok : checkTreeNode 12 85 15 [2,1,0,8,6,13,11,10,7,5,4] [] [] t207109 = true := by
  dsimp only [t207109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209961_ok,t209962_ok]
  decide +kernel
def t198997 : CertTree := (.advance 5 7 t207110)
theorem t198997_ok : checkTreeNode 12 85 14 [2,1,0,11,7,6,8,12,10,5,4] [] [] t198997 = true := by
  dsimp only [t198997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207110_ok]
  decide +kernel
def t198996 : CertTree := (.conflictDup 2 5 7 11)
theorem t198996_ok : checkTreeNode 12 85 14 [2,1,13,7,11,6,8,12,10,5,4] [] [] t198996 = true := by
  decide +kernel
def t198995 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t198995_ok : checkTreeNode 12 85 14 [2,1,0,7,11,6,8,12,10,5,4] [13] [] t198995 = true := by
  decide +kernel
def t198994 : CertTree := (.conflictDup 3 6 7 10)
theorem t198994_ok : checkTreeNode 12 85 14 [2,1,0,11,6,8,10,13,7,5,4] [] [] t198994 = true := by
  decide +kernel
def t198993 : CertTree := (.conflictDup 0 3 8 11)
theorem t198993_ok : checkTreeNode 12 85 14 [2,1,13,11,6,8,10,0,7,5,4] [] [] t198993 = true := by
  decide +kernel
def t198992 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198992_ok : checkTreeNode 12 85 14 [2,1,0,11,6,8,10,0,7,5,4] [13] [] t198992 = true := by
  decide +kernel
def t198991 : CertTree := (.advance 3 5 t207109)
theorem t198991_ok : checkTreeNode 12 85 14 [2,1,0,8,6,13,11,10,7,5,4] [] [] t198991 = true := by
  dsimp only [t198991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207109_ok]
  decide +kernel
def t198990 : CertTree := (.conflictDup 0 3 8 11)
theorem t198990_ok : checkTreeNode 12 85 14 [2,1,13,8,6,0,11,10,7,5,4] [] [] t198990 = true := by
  decide +kernel
def t198989 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198989_ok : checkTreeNode 12 85 14 [2,1,0,8,6,0,11,10,7,5,4] [13] [] t198989 = true := by
  decide +kernel
def t198988 : CertTree := (.conflictDup 3 6 7 11)
theorem t198988_ok : checkTreeNode 12 85 14 [2,1,0,8,6,13,10,11,7,5,4] [] [] t198988 = true := by
  decide +kernel
def t198987 : CertTree := (.conflictDup 0 3 8 11)
theorem t198987_ok : checkTreeNode 12 85 14 [2,1,13,8,6,0,10,11,7,5,4] [] [] t198987 = true := by
  decide +kernel
def t198986 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198986_ok : checkTreeNode 12 85 14 [2,1,0,8,6,0,10,11,7,5,4] [13] [] t198986 = true := by
  decide +kernel
def t198985 : CertTree := (.conflictDup 3 6 7 10)
theorem t198985_ok : checkTreeNode 12 85 14 [2,1,0,8,6,11,10,13,7,5,4] [] [] t198985 = true := by
  decide +kernel
def t198984 : CertTree := (.conflictDup 0 3 8 11)
theorem t198984_ok : checkTreeNode 12 85 14 [2,1,13,8,6,11,10,0,7,5,4] [] [] t198984 = true := by
  decide +kernel
def t198983 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198983_ok : checkTreeNode 12 85 14 [2,1,0,8,6,11,10,0,7,5,4] [13] [] t198983 = true := by
  decide +kernel
def t198982 : CertTree := (.conflictDup 5 7 8 10)
theorem t198982_ok : checkTreeNode 12 85 14 [2,1,11,0,6,10,8,7,13,5,4] [] [] t198982 = true := by
  decide +kernel
def t198981 : CertTree := (.conflictDup 1 4 5 8)
theorem t198981_ok : checkTreeNode 12 85 14 [2,1,11,13,6,10,8,7,0,5,4] [] [] t198981 = true := by
  decide +kernel
def t198980 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198980_ok : checkTreeNode 12 85 14 [2,1,11,0,6,10,8,7,0,5,4] [13] [] t198980 = true := by
  decide +kernel
def t180822 : CertTree := (.conflictDup 6 8 8 11)
theorem t180822_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,12,8,11,5,4] [] [] t180822 = true := by
  decide +kernel
def t180821 : CertTree := (.conflictDup 1 3 4 6)
theorem t180821_ok : checkTreeNode 12 85 13 [2,1,12,10,7,6,0,8,11,5,4] [] [] t180821 = true := by
  decide +kernel
def t180820 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180820_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,0,8,11,5,4] [12] [] t180820 = true := by
  decide +kernel
def t180819 : CertTree := (.advance 4 6 t198997)
theorem t180819_ok : checkTreeNode 12 85 13 [2,1,0,11,7,6,8,12,10,5,4] [] [] t180819 = true := by
  dsimp only [t180819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198997_ok]
  decide +kernel
def t180818 : CertTree := (.conflictDup 0 3 8 10)
theorem t180818_ok : checkTreeNode 12 85 13 [2,1,12,11,7,6,8,0,10,5,4] [] [] t180818 = true := by
  decide +kernel
def t180817 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180817_ok : checkTreeNode 12 85 13 [2,1,0,11,7,6,8,0,10,5,4] [12] [] t180817 = true := by
  decide +kernel
def t180816 : CertTree := (.conflictDup 6 8 8 11)
theorem t180816_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,12,11,5,4] [] [] t180816 = true := by
  decide +kernel
def t180815 : CertTree := (.conflictDup 1 3 4 6)
theorem t180815_ok : checkTreeNode 12 85 13 [2,1,12,10,7,6,8,0,11,5,4] [] [] t180815 = true := by
  decide +kernel
def t180814 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180814_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,0,11,5,4] [12] [] t180814 = true := by
  decide +kernel
def t180813 : CertTree := (.conflictDup 4 7 8 11)
theorem t180813_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,11,12,5,4] [] [] t180813 = true := by
  decide +kernel
def t180812 : CertTree := (.conflictDup 0 4 5 8)
theorem t180812_ok : checkTreeNode 12 85 13 [2,1,12,10,7,6,8,11,0,5,4] [] [] t180812 = true := by
  decide +kernel
def t180811 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180811_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,11,0,5,4] [12] [] t180811 = true := by
  decide +kernel
def t180810 : CertTree := (.conflictDup 4 7 7 11)
theorem t180810_ok : checkTreeNode 12 85 13 [2,1,0,7,12,6,10,11,8,5,4] [] [] t180810 = true := by
  decide +kernel
def t180809 : CertTree := (.conflictDup 1 3 8 10)
theorem t180809_ok : checkTreeNode 12 85 13 [2,1,12,7,0,6,10,11,8,5,4] [] [] t180809 = true := by
  decide +kernel
def t180808 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180808_ok : checkTreeNode 12 85 13 [2,1,0,7,0,6,10,11,8,5,4] [12] [] t180808 = true := by
  decide +kernel
def t180807 : CertTree := (.branch false t198995 [(2,t198996)])
theorem t180807_ok : checkTreeNode 12 85 13 [2,1,0,7,11,6,8,12,10,5,4] [] [] t180807 = true := by
  dsimp only [t180807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198995_ok,t198996_ok]
  decide +kernel
def t180806 : CertTree := (.conflictDup 2 4 8 11)
theorem t180806_ok : checkTreeNode 12 85 13 [2,1,12,7,11,6,8,0,10,5,4] [] [] t180806 = true := by
  decide +kernel
def t180805 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180805_ok : checkTreeNode 12 85 13 [2,1,0,7,11,6,8,0,10,5,4] [12] [] t180805 = true := by
  decide +kernel
def t180804 : CertTree := (.conflictDup 4 7 7 10)
theorem t180804_ok : checkTreeNode 12 85 13 [2,1,0,7,12,6,8,10,11,5,4] [] [] t180804 = true := by
  decide +kernel
def t180803 : CertTree := (.conflictDup 1 4 8 11)
theorem t180803_ok : checkTreeNode 12 85 13 [2,1,12,7,0,6,8,10,11,5,4] [] [] t180803 = true := by
  decide +kernel
def t180802 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180802_ok : checkTreeNode 12 85 13 [2,1,0,7,0,6,8,10,11,5,4] [12] [] t180802 = true := by
  decide +kernel
def t180801 : CertTree := (.conflictDup 3 5 8 10)
theorem t180801_ok : checkTreeNode 12 85 13 [2,1,0,7,10,6,8,11,12,5,4] [] [] t180801 = true := by
  decide +kernel
def t180800 : CertTree := (.conflictDup 2 4 6 8)
theorem t180800_ok : checkTreeNode 12 85 13 [2,1,12,7,10,6,8,11,0,5,4] [] [] t180800 = true := by
  decide +kernel
def t180799 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180799_ok : checkTreeNode 12 85 13 [2,1,0,7,10,6,8,11,0,5,4] [12] [] t180799 = true := by
  decide +kernel
def t180798 : CertTree := (.branch false t198992 [(2,t198993),(7,t198994)])
theorem t180798_ok : checkTreeNode 12 85 13 [2,1,0,11,6,8,10,0,7,5,4] [] [] t180798 = true := by
  dsimp only [t180798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198992_ok,t198993_ok,t198994_ok]
  decide +kernel
def t180797 : CertTree := (.branch false t198989 [(2,t198990),(5,t198991)])
theorem t180797_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,11,10,7,5,4] [] [] t180797 = true := by
  dsimp only [t180797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198989_ok,t198990_ok,t198991_ok]
  decide +kernel
def t180796 : CertTree := (.branch false t198986 [(2,t198987),(5,t198988)])
theorem t180796_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,10,11,7,5,4] [] [] t180796 = true := by
  dsimp only [t180796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198986_ok,t198987_ok,t198988_ok]
  decide +kernel
def t180795 : CertTree := (.branch false t198983 [(2,t198984),(7,t198985)])
theorem t180795_ok : checkTreeNode 12 85 13 [2,1,0,8,6,11,10,0,7,5,4] [] [] t180795 = true := by
  dsimp only [t180795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198983_ok,t198984_ok,t198985_ok]
  decide +kernel
def t180794 : CertTree := (.conflictDup 4 6 6 8)
theorem t180794_ok : checkTreeNode 12 85 13 [2,1,0,10,6,12,11,7,8,5,4] [] [] t180794 = true := by
  decide +kernel
def t180793 : CertTree := (.conflictDup 1 3 8 10)
theorem t180793_ok : checkTreeNode 12 85 13 [2,1,12,10,6,0,11,7,8,5,4] [] [] t180793 = true := by
  decide +kernel
def t180792 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180792_ok : checkTreeNode 12 85 13 [2,1,0,10,6,0,11,7,8,5,4] [12] [] t180792 = true := by
  decide +kernel
def t180791 : CertTree := (.conflictDup 3 5 8 10)
theorem t180791_ok : checkTreeNode 12 85 13 [2,1,0,11,6,10,8,7,12,5,4] [] [] t180791 = true := by
  decide +kernel
def t180790 : CertTree := (.conflictDup 0 3 6 8)
theorem t180790_ok : checkTreeNode 12 85 13 [2,1,12,11,6,10,8,7,0,5,4] [] [] t180790 = true := by
  decide +kernel
def t180789 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180789_ok : checkTreeNode 12 85 13 [2,1,0,11,6,10,8,7,0,5,4] [12] [] t180789 = true := by
  decide +kernel
def t180788 : CertTree := (.branch false t198980 [(3,t198981),(8,t198982)])
theorem t180788_ok : checkTreeNode 12 85 13 [2,1,11,0,6,10,8,7,0,5,4] [] [] t180788 = true := by
  dsimp only [t180788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198980_ok,t198981_ok,t198982_ok]
  decide +kernel
def t180787 : CertTree := (.conflictDup 4 6 8 10)
theorem t180787_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,8,7,12,5,4] [] [] t180787 = true := by
  decide +kernel
def t180786 : CertTree := (.conflictDup 0 3 6 8)
theorem t180786_ok : checkTreeNode 12 85 13 [2,1,12,10,6,11,8,7,0,5,4] [] [] t180786 = true := by
  decide +kernel
def t180785 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180785_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,8,7,0,5,4] [12] [] t180785 = true := by
  decide +kernel
def t180784 : CertTree := (.conflictDup 3 6 7 10)
theorem t180784_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,11,7,12,5,4] [] [] t180784 = true := by
  decide +kernel
def t180783 : CertTree := (.conflictDup 0 4 4 7)
theorem t180783_ok : checkTreeNode 12 85 13 [2,1,12,10,6,8,11,7,0,5,4] [] [] t180783 = true := by
  decide +kernel
def t180782 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180782_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,11,7,0,5,4] [12] [] t180782 = true := by
  decide +kernel
def t180781 : CertTree := (.conflictDup 3 6 7 11)
theorem t180781_ok : checkTreeNode 12 85 13 [2,1,0,8,6,12,11,7,10,5,4] [] [] t180781 = true := by
  decide +kernel
def t180780 : CertTree := (.conflictDup 0 3 8 10)
theorem t180780_ok : checkTreeNode 12 85 13 [2,1,12,8,6,0,11,7,10,5,4] [] [] t180780 = true := by
  decide +kernel
def t180779 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180779_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,11,7,10,5,4] [12] [] t180779 = true := by
  decide +kernel
def t180778 : CertTree := (.conflictDup 4 6 7 9)
theorem t180778_ok : checkTreeNode 12 85 13 [2,1,0,8,6,12,10,7,11,5,4] [] [] t180778 = true := by
  decide +kernel
def t180777 : CertTree := (.conflictDup 2 4 8 11)
theorem t180777_ok : checkTreeNode 12 85 13 [2,1,12,8,6,0,10,7,11,5,4] [] [] t180777 = true := by
  decide +kernel
def t180776 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180776_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,10,7,11,5,4] [12] [] t180776 = true := by
  decide +kernel
def t180775 : CertTree := (.conflictDup 5 7 8 11)
theorem t180775_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,11,7,12,5,4] [] [] t180775 = true := by
  decide +kernel
def t180774 : CertTree := (.conflictDup 1 4 5 7)
theorem t180774_ok : checkTreeNode 12 85 13 [2,1,12,8,6,10,11,7,0,5,4] [] [] t180774 = true := by
  decide +kernel
def t180773 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180773_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,11,7,0,5,4] [12] [] t180773 = true := by
  decide +kernel
def t149601 : CertTree := (.conflictDup 6 8 8 11)
theorem t149601_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,11,8,10,5,4] [] [] t149601 = true := by
  decide +kernel
def t149600 : CertTree := (.conflictDup 3 5 7 9)
theorem t149600_ok : checkTreeNode 12 85 12 [2,1,0,11,7,6,0,8,10,5,4] [] [] t149600 = true := by
  decide +kernel
def t149599 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t149599_ok : checkTreeNode 12 85 12 [2,1,11,0,7,6,0,8,10,5,4] [] [] t149599 = true := by
  decide +kernel
def t149598 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149598_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,0,8,10,5,4] [11] [] t149598 = true := by
  decide +kernel
def t149597 : CertTree := (.conflictDup 5 7 8 10)
theorem t149597_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,10,8,11,5,4] [] [] t149597 = true := by
  decide +kernel
def t149596 : CertTree := (.conflictDup 3 5 6 8)
theorem t149596_ok : checkTreeNode 12 85 12 [2,1,0,11,7,6,10,8,0,5,4] [] [] t149596 = true := by
  decide +kernel
def t149595 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t149595_ok : checkTreeNode 12 85 12 [2,1,11,0,7,6,10,8,0,5,4] [] [] t149595 = true := by
  decide +kernel
def t149594 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149594_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,10,8,0,5,4] [11] [] t149594 = true := by
  decide +kernel
def t149593 : CertTree := (.branch false t180820 [(2,t180821),(6,t180822)])
theorem t149593_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,0,8,11,5,4] [] [] t149593 = true := by
  dsimp only [t149593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180820_ok,t180821_ok,t180822_ok]
  decide +kernel
def t149592 : CertTree := (.conflictDup 3 5 5 7)
theorem t149592_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,11,8,0,5,4] [] [] t149592 = true := by
  decide +kernel
def t149591 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t149591_ok : checkTreeNode 12 85 12 [2,1,11,10,7,6,0,8,0,5,4] [] [] t149591 = true := by
  decide +kernel
def t149590 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149590_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,0,8,0,5,4] [11] [] t149590 = true := by
  decide +kernel
def t149589 : CertTree := (.conflictDup 6 8 8 11)
theorem t149589_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,8,11,10,5,4] [] [] t149589 = true := by
  decide +kernel
def t149588 : CertTree := (.branch false t180817 [(2,t180818),(7,t180819)])
theorem t149588_ok : checkTreeNode 12 85 12 [2,1,0,11,7,6,8,0,10,5,4] [] [] t149588 = true := by
  dsimp only [t149588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180817_ok,t180818_ok,t180819_ok]
  decide +kernel
def t149587 : CertTree := (.conflictDup 0 3 5 7)
theorem t149587_ok : checkTreeNode 12 85 12 [2,1,11,0,7,6,8,0,10,5,4] [] [] t149587 = true := by
  decide +kernel
def t149586 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t149586_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,8,0,10,5,4] [11] [] t149586 = true := by
  decide +kernel
def t149585 : CertTree := (.conflictDup 4 7 7 9)
theorem t149585_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,8,10,11,5,4] [] [] t149585 = true := by
  decide +kernel
def t149584 : CertTree := (.conflictDup 3 5 6 8)
theorem t149584_ok : checkTreeNode 12 85 12 [2,1,0,11,7,6,8,10,0,5,4] [] [] t149584 = true := by
  decide +kernel
def t149583 : CertTree := (.conflictDup 0 3 5 7)
theorem t149583_ok : checkTreeNode 12 85 12 [2,1,11,0,7,6,8,10,0,5,4] [] [] t149583 = true := by
  decide +kernel
def t149582 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149582_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,8,10,0,5,4] [11] [] t149582 = true := by
  decide +kernel
def t149581 : CertTree := (.branch false t180814 [(2,t180815),(7,t180816)])
theorem t149581_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,8,0,11,5,4] [] [] t149581 = true := by
  dsimp only [t149581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180814_ok,t180815_ok,t180816_ok]
  decide +kernel
def t149580 : CertTree := (.branch false t180811 [(2,t180812),(8,t180813)])
theorem t149580_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,8,11,0,5,4] [] [] t149580 = true := by
  dsimp only [t149580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180811_ok,t180812_ok,t180813_ok]
  decide +kernel
def t149579 : CertTree := (.conflictDup 0 3 5 7)
theorem t149579_ok : checkTreeNode 12 85 12 [2,1,11,10,7,6,8,0,0,5,4] [] [] t149579 = true := by
  decide +kernel
def t149578 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149578_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,8,0,0,5,4] [11] [] t149578 = true := by
  decide +kernel
def t149577 : CertTree := (.conflictDup 3 6 7 9)
theorem t149577_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,0,10,11,5,4] [] [] t149577 = true := by
  decide +kernel
def t149576 : CertTree := (.conflictDup 3 6 6 8)
theorem t149576_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,11,10,0,5,4] [] [] t149576 = true := by
  decide +kernel
def t149575 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t149575_ok : checkTreeNode 12 85 12 [2,1,11,8,7,6,0,10,0,5,4] [] [] t149575 = true := by
  decide +kernel
def t149574 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149574_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,0,10,0,5,4] [11] [] t149574 = true := by
  decide +kernel
def t149573 : CertTree := (.conflictDup 5 7 8 10)
theorem t149573_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,10,0,11,5,4] [] [] t149573 = true := by
  decide +kernel
def t149572 : CertTree := (.conflictDup 3 6 6 8)
theorem t149572_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,10,11,0,5,4] [] [] t149572 = true := by
  decide +kernel
def t149571 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t149571_ok : checkTreeNode 12 85 12 [2,1,11,8,7,6,10,0,0,5,4] [] [] t149571 = true := by
  decide +kernel
def t149570 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149570_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,10,0,0,5,4] [11] [] t149570 = true := by
  decide +kernel
def t149569 : CertTree := (.conflictDup 5 7 8 11)
theorem t149569_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,11,10,8,5,4] [] [] t149569 = true := by
  decide +kernel
def t149568 : CertTree := (.conflictDup 4 6 8 11)
theorem t149568_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,0,10,8,5,4] [] [] t149568 = true := by
  decide +kernel
def t149567 : CertTree := (.conflictDup 2 4 7 9)
theorem t149567_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,0,10,8,5,4] [] [] t149567 = true := by
  decide +kernel
def t149566 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149566_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,0,10,8,5,4] [11] [] t149566 = true := by
  decide +kernel
def t149565 : CertTree := (.branch false t180808 [(2,t180809),(4,t180810)])
theorem t149565_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,11,8,5,4] [] [] t149565 = true := by
  dsimp only [t149565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180808_ok,t180809_ok,t180810_ok]
  decide +kernel
def t149564 : CertTree := (.conflictDup 4 6 8 11)
theorem t149564_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,10,0,8,5,4] [] [] t149564 = true := by
  decide +kernel
def t149563 : CertTree := (.dual 10000 [(3333,p 0x132107162948),(3334,p 0x294a)] [])
theorem t149563_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,10,0,8,5,4] [] [] t149563 = true := by
  decide +kernel
def t149562 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149562_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,0,8,5,4] [11] [] t149562 = true := by
  decide +kernel
def t149561 : CertTree := (.conflictDup 6 8 8 11)
theorem t149561_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,11,8,10,5,4] [] [] t149561 = true := by
  decide +kernel
def t149560 : CertTree := (.conflictDup 3 5 7 9)
theorem t149560_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,0,8,10,5,4] [] [] t149560 = true := by
  decide +kernel
def t149559 : CertTree := (.conflictDup 1 4 8 11)
theorem t149559_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,0,8,10,5,4] [] [] t149559 = true := by
  decide +kernel
def t149558 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149558_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,0,8,10,5,4] [11] [] t149558 = true := by
  decide +kernel
def t149557 : CertTree := (.conflictDup 5 7 8 10)
theorem t149557_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,8,11,5,4] [] [] t149557 = true := by
  decide +kernel
def t149556 : CertTree := (.conflictDup 3 5 6 8)
theorem t149556_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,10,8,0,5,4] [] [] t149556 = true := by
  decide +kernel
def t149555 : CertTree := (.conflictDup 2 4 6 8)
theorem t149555_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,10,8,0,5,4] [] [] t149555 = true := by
  decide +kernel
def t149554 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149554_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,8,0,5,4] [11] [] t149554 = true := by
  decide +kernel
def t149553 : CertTree := (.conflictDup 4 6 8 10)
theorem t149553_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,0,8,11,5,4] [] [] t149553 = true := by
  decide +kernel
def t149552 : CertTree := (.conflictDup 3 5 5 7)
theorem t149552_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,11,8,0,5,4] [] [] t149552 = true := by
  decide +kernel
def t149551 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t149551_ok : checkTreeNode 12 85 12 [2,1,11,7,10,6,0,8,0,5,4] [] [] t149551 = true := by
  decide +kernel
def t149550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149550_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,0,8,0,5,4] [11] [] t149550 = true := by
  decide +kernel
def t149549 : CertTree := (.conflictDup 6 8 8 11)
theorem t149549_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,8,11,10,5,4] [] [] t149549 = true := by
  decide +kernel
def t149548 : CertTree := (.branch false t180805 [(2,t180806),(7,t180807)])
theorem t149548_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,8,0,10,5,4] [] [] t149548 = true := by
  dsimp only [t149548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180805_ok,t180806_ok,t180807_ok]
  decide +kernel
def t149547 : CertTree := (.conflictDup 1 4 8 11)
theorem t149547_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,8,0,10,5,4] [] [] t149547 = true := by
  decide +kernel
def t149546 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149546_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,8,0,10,5,4] [11] [] t149546 = true := by
  decide +kernel
def t149545 : CertTree := (.branch false t180802 [(2,t180803),(4,t180804)])
theorem t149545_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,8,10,11,5,4] [] [] t149545 = true := by
  dsimp only [t149545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180802_ok,t180803_ok,t180804_ok]
  decide +kernel
def t149544 : CertTree := (.conflictDup 3 5 6 8)
theorem t149544_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,8,10,0,5,4] [] [] t149544 = true := by
  decide +kernel
def t149543 : CertTree := (.conflictDup 2 4 6 8)
theorem t149543_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,8,10,0,5,4] [] [] t149543 = true := by
  decide +kernel
def t149542 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149542_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,8,10,0,5,4] [11] [] t149542 = true := by
  decide +kernel
def t149541 : CertTree := (.conflictDup 4 6 8 10)
theorem t149541_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,8,0,11,5,4] [] [] t149541 = true := by
  decide +kernel
def t149540 : CertTree := (.branch false t180799 [(2,t180800),(8,t180801)])
theorem t149540_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,8,11,0,5,4] [] [] t149540 = true := by
  dsimp only [t149540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180799_ok,t180800_ok,t180801_ok]
  decide +kernel
def t149539 : CertTree := (.conflictDup 0 3 5 7)
theorem t149539_ok : checkTreeNode 12 85 12 [2,1,11,7,10,6,8,0,0,5,4] [] [] t149539 = true := by
  decide +kernel
def t149538 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149538_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,8,0,0,5,4] [11] [] t149538 = true := by
  decide +kernel
def t149537 : CertTree := (.conflictDup 3 6 7 9)
theorem t149537_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,0,10,11,5,4] [] [] t149537 = true := by
  decide +kernel
def t149536 : CertTree := (.conflictDup 3 6 6 8)
theorem t149536_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,11,10,0,5,4] [] [] t149536 = true := by
  decide +kernel
def t149535 : CertTree := (.conflictDup 0 3 4 6)
theorem t149535_ok : checkTreeNode 12 85 12 [2,1,11,7,8,6,0,10,0,5,4] [] [] t149535 = true := by
  decide +kernel
def t149534 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149534_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,0,10,0,5,4] [11] [] t149534 = true := by
  decide +kernel
def t149533 : CertTree := (.conflictDup 5 7 8 10)
theorem t149533_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,10,0,11,5,4] [] [] t149533 = true := by
  decide +kernel
def t149532 : CertTree := (.conflictDup 3 6 6 8)
theorem t149532_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,10,11,0,5,4] [] [] t149532 = true := by
  decide +kernel
def t149531 : CertTree := (.conflictDup 0 3 4 6)
theorem t149531_ok : checkTreeNode 12 85 12 [2,1,11,7,8,6,10,0,0,5,4] [] [] t149531 = true := by
  decide +kernel
def t149530 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149530_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,10,0,0,5,4] [11] [] t149530 = true := by
  decide +kernel
def t149529 : CertTree := (.conflictDup 4 6 7 9)
theorem t149529_ok : checkTreeNode 12 85 12 [2,1,0,0,6,11,8,10,7,5,4] [] [] t149529 = true := by
  decide +kernel
def t149528 : CertTree := (.conflictDup 3 5 7 9)
theorem t149528_ok : checkTreeNode 12 85 12 [2,1,0,11,6,0,8,10,7,5,4] [] [] t149528 = true := by
  decide +kernel
def t149527 : CertTree := (.conflictDup 1 3 8 10)
theorem t149527_ok : checkTreeNode 12 85 12 [2,1,11,0,6,0,8,10,7,5,4] [] [] t149527 = true := by
  decide +kernel
def t149526 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149526_ok : checkTreeNode 12 85 12 [2,1,0,0,6,0,8,10,7,5,4] [11] [] t149526 = true := by
  decide +kernel
def t149525 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t149525_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,11,10,7,5,4] [] [] t149525 = true := by
  decide +kernel
def t149524 : CertTree := (.conflictDup 3 5 7 9)
theorem t149524_ok : checkTreeNode 12 85 12 [2,1,0,11,6,8,0,10,7,5,4] [] [] t149524 = true := by
  decide +kernel
def t149523 : CertTree := (.conflictDup 1 3 8 10)
theorem t149523_ok : checkTreeNode 12 85 12 [2,1,11,0,6,8,0,10,7,5,4] [] [] t149523 = true := by
  decide +kernel
def t149522 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149522_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,0,10,7,5,4] [11] [] t149522 = true := by
  decide +kernel
def t149521 : CertTree := (.conflictDup 5 7 7 9)
theorem t149521_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,10,11,7,5,4] [] [] t149521 = true := by
  decide +kernel
def t149520 : CertTree := (.advance 8 10 t180798)
theorem t149520_ok : checkTreeNode 12 85 12 [2,1,0,11,6,8,10,0,7,5,4] [] [] t149520 = true := by
  dsimp only [t149520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180798_ok]
  decide +kernel
def t149519 : CertTree := (.conflictDup 1 3 8 10)
theorem t149519_ok : checkTreeNode 12 85 12 [2,1,11,0,6,8,10,0,7,5,4] [] [] t149519 = true := by
  decide +kernel
def t149518 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t149518_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,10,0,7,5,4] [11] [] t149518 = true := by
  decide +kernel
def t149517 : CertTree := (.advance 8 10 t180797)
theorem t149517_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,11,10,7,5,4] [] [] t149517 = true := by
  dsimp only [t149517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180797_ok]
  decide +kernel
def t149516 : CertTree := (.conflictDup 4 6 7 9)
theorem t149516_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,0,10,7,5,4] [] [] t149516 = true := by
  decide +kernel
def t149515 : CertTree := (.conflictDup 1 3 8 10)
theorem t149515_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,0,10,7,5,4] [] [] t149515 = true := by
  decide +kernel
def t149514 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149514_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,0,10,7,5,4] [11] [] t149514 = true := by
  decide +kernel
def t149513 : CertTree := (.advance 8 10 t180796)
theorem t149513_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,10,11,7,5,4] [] [] t149513 = true := by
  dsimp only [t149513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180796_ok]
  decide +kernel
def t149512 : CertTree := (.advance 8 10 t180795)
theorem t149512_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,10,0,7,5,4] [] [] t149512 = true := by
  dsimp only [t149512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180795_ok]
  decide +kernel
def t149511 : CertTree := (.conflictDup 1 3 8 10)
theorem t149511_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,10,0,7,5,4] [] [] t149511 = true := by
  decide +kernel
def t149510 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149510_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,10,0,7,5,4] [11] [] t149510 = true := by
  decide +kernel
def t149509 : CertTree := (.branch false t180792 [(2,t180793),(5,t180794)])
theorem t149509_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,11,7,8,5,4] [] [] t149509 = true := by
  dsimp only [t149509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180792_ok,t180793_ok,t180794_ok]
  decide +kernel
def t149508 : CertTree := (.conflictDup 4 6 8 11)
theorem t149508_ok : checkTreeNode 12 85 12 [2,1,0,10,6,11,0,7,8,5,4] [] [] t149508 = true := by
  decide +kernel
def t149507 : CertTree := (.conflictDup 0 4 7 11)
theorem t149507_ok : checkTreeNode 12 85 12 [2,1,11,10,6,0,0,7,8,5,4] [] [] t149507 = true := by
  decide +kernel
def t149506 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149506_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,0,7,8,5,4] [11] [] t149506 = true := by
  decide +kernel
def t149505 : CertTree := (.conflictDup 4 6 8 10)
theorem t149505_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,8,7,11,5,4] [] [] t149505 = true := by
  decide +kernel
def t149504 : CertTree := (.branch false t180789 [(2,t180790),(8,t180791)])
theorem t149504_ok : checkTreeNode 12 85 12 [2,1,0,11,6,10,8,7,0,5,4] [] [] t149504 = true := by
  dsimp only [t149504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180789_ok,t180790_ok,t180791_ok]
  decide +kernel
def t149503 : CertTree := (.advance 1 3 t180788)
theorem t149503_ok : checkTreeNode 12 85 12 [2,1,11,0,6,10,8,7,0,5,4] [] [] t149503 = true := by
  dsimp only [t149503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180788_ok]
  decide +kernel
def t149502 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149502_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,8,7,0,5,4] [11] [] t149502 = true := by
  decide +kernel
def t149501 : CertTree := (.conflictDup 3 5 8 10)
theorem t149501_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,8,7,11,5,4] [] [] t149501 = true := by
  decide +kernel
def t149500 : CertTree := (.branch false t180785 [(2,t180786),(8,t180787)])
theorem t149500_ok : checkTreeNode 12 85 12 [2,1,0,10,6,11,8,7,0,5,4] [] [] t149500 = true := by
  dsimp only [t149500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180785_ok,t180786_ok,t180787_ok]
  decide +kernel
def t149499 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t149499_ok : checkTreeNode 12 85 12 [2,1,11,10,6,0,8,7,0,5,4] [] [] t149499 = true := by
  decide +kernel
def t149498 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149498_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,8,7,0,5,4] [11] [] t149498 = true := by
  decide +kernel
def t149497 : CertTree := (.conflictDup 5 7 8 11)
theorem t149497_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,11,7,10,5,4] [] [] t149497 = true := by
  decide +kernel
def t149496 : CertTree := (.conflictDup 3 5 7 9)
theorem t149496_ok : checkTreeNode 12 85 12 [2,1,0,11,6,8,0,7,10,5,4] [] [] t149496 = true := by
  decide +kernel
def t149495 : CertTree := (.conflictDup 0 3 4 6)
theorem t149495_ok : checkTreeNode 12 85 12 [2,1,11,0,6,8,0,7,10,5,4] [] [] t149495 = true := by
  decide +kernel
def t149494 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149494_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,0,7,10,5,4] [11] [] t149494 = true := by
  decide +kernel
def t149493 : CertTree := (.conflictDup 5 7 7 9)
theorem t149493_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,10,7,11,5,4] [] [] t149493 = true := by
  decide +kernel
def t149492 : CertTree := (.conflictDup 3 5 6 8)
theorem t149492_ok : checkTreeNode 12 85 12 [2,1,0,11,6,8,10,7,0,5,4] [] [] t149492 = true := by
  decide +kernel
def t149491 : CertTree := (.conflictDup 0 3 4 6)
theorem t149491_ok : checkTreeNode 12 85 12 [2,1,11,0,6,8,10,7,0,5,4] [] [] t149491 = true := by
  decide +kernel
def t149490 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149490_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,10,7,0,5,4] [11] [] t149490 = true := by
  decide +kernel
def t149489 : CertTree := (.conflictDup 3 5 8 10)
theorem t149489_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,0,7,11,5,4] [] [] t149489 = true := by
  decide +kernel
def t149488 : CertTree := (.branch false t180782 [(2,t180783),(8,t180784)])
theorem t149488_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,11,7,0,5,4] [] [] t149488 = true := by
  dsimp only [t149488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180782_ok,t180783_ok,t180784_ok]
  decide +kernel
def t149487 : CertTree := (.conflictDup 0 3 4 6)
theorem t149487_ok : checkTreeNode 12 85 12 [2,1,11,10,6,8,0,7,0,5,4] [] [] t149487 = true := by
  decide +kernel
def t149486 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149486_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,0,7,0,5,4] [11] [] t149486 = true := by
  decide +kernel
def t149485 : CertTree := (.branch false t180779 [(2,t180780),(5,t180781)])
theorem t149485_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,11,7,10,5,4] [] [] t149485 = true := by
  dsimp only [t149485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180779_ok,t180780_ok,t180781_ok]
  decide +kernel
def t149484 : CertTree := (.conflictDup 4 6 7 9)
theorem t149484_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,0,7,10,5,4] [] [] t149484 = true := by
  decide +kernel
def t149483 : CertTree := (.conflictDup 2 4 8 11)
theorem t149483_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,0,7,10,5,4] [] [] t149483 = true := by
  decide +kernel
def t149482 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149482_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,0,7,10,5,4] [11] [] t149482 = true := by
  decide +kernel
def t149481 : CertTree := (.branch false t180776 [(2,t180777),(5,t180778)])
theorem t149481_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,10,7,11,5,4] [] [] t149481 = true := by
  dsimp only [t149481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180776_ok,t180777_ok,t180778_ok]
  decide +kernel
def t149480 : CertTree := (.conflictDup 4 6 6 8)
theorem t149480_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,10,7,0,5,4] [] [] t149480 = true := by
  decide +kernel
def t149479 : CertTree := (.conflictDup 0 3 3 5)
theorem t149479_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,10,7,0,5,4] [] [] t149479 = true := by
  decide +kernel
def t149478 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149478_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,10,7,0,5,4] [11] [] t149478 = true := by
  decide +kernel
def t149477 : CertTree := (.conflictDup 4 6 8 10)
theorem t149477_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,0,7,11,5,4] [] [] t149477 = true := by
  decide +kernel
def t149476 : CertTree := (.branch false t180773 [(2,t180774),(8,t180775)])
theorem t149476_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,11,7,0,5,4] [] [] t149476 = true := by
  dsimp only [t149476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180773_ok,t180774_ok,t180775_ok]
  decide +kernel
def t149475 : CertTree := (.conflictDup 0 3 3 5)
theorem t149475_ok : checkTreeNode 12 85 12 [2,1,11,8,6,10,0,7,0,5,4] [] [] t149475 = true := by
  decide +kernel
def t149474 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149474_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,0,7,0,5,4] [11] [] t149474 = true := by
  decide +kernel
def t110331 : CertTree := (.branch false t149598 [(2,t149599),(3,t149600),(6,t149601)])
theorem t110331_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,0,8,10,5,4] [] [] t110331 = true := by
  dsimp only [t110331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149598_ok,t149599_ok,t149600_ok,t149601_ok]
  decide +kernel
def t110330 : CertTree := (.branch false t149594 [(2,t149595),(3,t149596),(8,t149597)])
theorem t110330_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,10,8,0,5,4] [] [] t110330 = true := by
  dsimp only [t110330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149594_ok,t149595_ok,t149596_ok,t149597_ok]
  decide +kernel
def t110329 : CertTree := (.branch false t149590 [(2,t149591),(6,t149592),(8,t149593)])
theorem t110329_ok : checkTreeNode 12 85 11 [2,1,0,10,7,6,0,8,0,5,4] [] [] t110329 = true := by
  dsimp only [t110329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149590_ok,t149591_ok,t149592_ok,t149593_ok]
  decide +kernel
def t110328 : CertTree := (.conflictDup 0 3 4 6)
theorem t110328_ok : checkTreeNode 12 85 11 [2,1,10,0,7,6,0,8,0,5,4] [] [] t110328 = true := by
  decide +kernel
def t110327 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110327_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,0,8,0,5,4] [10] [] t110327 = true := by
  decide +kernel
def t110326 : CertTree := (.branch false t149586 [(2,t149587),(3,t149588),(7,t149589)])
theorem t110326_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,8,0,10,5,4] [] [] t110326 = true := by
  dsimp only [t110326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149586_ok,t149587_ok,t149588_ok,t149589_ok]
  decide +kernel
def t110325 : CertTree := (.branch false t149582 [(2,t149583),(3,t149584),(8,t149585)])
theorem t110325_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,8,10,0,5,4] [] [] t110325 = true := by
  dsimp only [t110325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149582_ok,t149583_ok,t149584_ok,t149585_ok]
  decide +kernel
def t110324 : CertTree := (.branch false t149578 [(2,t149579),(7,t149580),(8,t149581)])
theorem t110324_ok : checkTreeNode 12 85 11 [2,1,0,10,7,6,8,0,0,5,4] [] [] t110324 = true := by
  dsimp only [t110324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149578_ok,t149579_ok,t149580_ok,t149581_ok]
  decide +kernel
def t110323 : CertTree := (.conflictDup 0 3 4 6)
theorem t110323_ok : checkTreeNode 12 85 11 [2,1,10,0,7,6,8,0,0,5,4] [] [] t110323 = true := by
  decide +kernel
def t110322 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110322_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,8,0,0,5,4] [10] [] t110322 = true := by
  decide +kernel
def t110321 : CertTree := (.conflictDup 3 5 8 10)
theorem t110321_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,0,10,5,4] [] [] t110321 = true := by
  decide +kernel
def t110320 : CertTree := (.branch false t149574 [(2,t149575),(6,t149576),(8,t149577)])
theorem t110320_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,10,0,5,4] [] [] t110320 = true := by
  dsimp only [t110320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149574_ok,t149575_ok,t149576_ok,t149577_ok]
  decide +kernel
def t110319 : CertTree := (.branch false t149570 [(2,t149571),(7,t149572),(8,t149573)])
theorem t110319_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,10,0,0,5,4] [] [] t110319 = true := by
  dsimp only [t110319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149570_ok,t149571_ok,t149572_ok,t149573_ok]
  decide +kernel
def t110318 : CertTree := (.conflictDup 0 3 4 6)
theorem t110318_ok : checkTreeNode 12 85 11 [2,1,10,8,7,6,0,0,0,5,4] [] [] t110318 = true := by
  decide +kernel
def t110317 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110317_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,0,0,5,4] [10] [] t110317 = true := by
  decide +kernel
def t110316 : CertTree := (.branch false t149566 [(2,t149567),(4,t149568),(6,t149569)])
theorem t110316_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,10,8,5,4] [] [] t110316 = true := by
  dsimp only [t110316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149566_ok,t149567_ok,t149568_ok,t149569_ok]
  decide +kernel
def t110315 : CertTree := (.branch false t149562 [(2,t149563),(4,t149564),(7,t149565)])
theorem t110315_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,10,0,8,5,4] [] [] t110315 = true := by
  dsimp only [t110315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149562_ok,t149563_ok,t149564_ok,t149565_ok]
  decide +kernel
def t110314 : CertTree := (.conflictDup 3 5 8 11)
theorem t110314_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,0,0,8,5,4] [] [] t110314 = true := by
  decide +kernel
def t110313 : CertTree := (.conflictDup 2 4 8 11)
theorem t110313_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,0,0,8,5,4] [] [] t110313 = true := by
  decide +kernel
def t110312 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110312_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,0,8,5,4] [10] [] t110312 = true := by
  decide +kernel
def t110311 : CertTree := (.branch false t149558 [(2,t149559),(4,t149560),(6,t149561)])
theorem t110311_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,8,10,5,4] [] [] t110311 = true := by
  dsimp only [t110311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149558_ok,t149559_ok,t149560_ok,t149561_ok]
  decide +kernel
def t110310 : CertTree := (.branch false t149554 [(2,t149555),(4,t149556),(8,t149557)])
theorem t110310_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,10,8,0,5,4] [] [] t110310 = true := by
  dsimp only [t110310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149554_ok,t149555_ok,t149556_ok,t149557_ok]
  decide +kernel
def t110309 : CertTree := (.branch false t149550 [(2,t149551),(6,t149552),(8,t149553)])
theorem t110309_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,0,8,0,5,4] [] [] t110309 = true := by
  dsimp only [t110309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149550_ok,t149551_ok,t149552_ok,t149553_ok]
  decide +kernel
def t110308 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t110308_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,0,8,0,5,4] [] [] t110308 = true := by
  decide +kernel
def t110307 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110307_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,8,0,5,4] [10] [] t110307 = true := by
  decide +kernel
def t110306 : CertTree := (.branch false t149546 [(2,t149547),(4,t149548),(7,t149549)])
theorem t110306_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,8,0,10,5,4] [] [] t110306 = true := by
  dsimp only [t110306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149546_ok,t149547_ok,t149548_ok,t149549_ok]
  decide +kernel
def t110305 : CertTree := (.branch false t149542 [(2,t149543),(4,t149544),(8,t149545)])
theorem t110305_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,8,10,0,5,4] [] [] t110305 = true := by
  dsimp only [t110305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149542_ok,t149543_ok,t149544_ok,t149545_ok]
  decide +kernel
def t110304 : CertTree := (.branch false t149538 [(2,t149539),(7,t149540),(8,t149541)])
theorem t110304_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,8,0,0,5,4] [] [] t110304 = true := by
  dsimp only [t110304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149538_ok,t149539_ok,t149540_ok,t149541_ok]
  decide +kernel
def t110303 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t110303_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,8,0,0,5,4] [] [] t110303 = true := by
  decide +kernel
def t110302 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110302_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,8,0,0,5,4] [10] [] t110302 = true := by
  decide +kernel
def t110301 : CertTree := (.conflictDup 3 5 8 10)
theorem t110301_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,0,10,5,4] [] [] t110301 = true := by
  decide +kernel
def t110300 : CertTree := (.branch false t149534 [(2,t149535),(6,t149536),(8,t149537)])
theorem t110300_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,10,0,5,4] [] [] t110300 = true := by
  dsimp only [t110300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149534_ok,t149535_ok,t149536_ok,t149537_ok]
  decide +kernel
def t110299 : CertTree := (.branch false t149530 [(2,t149531),(7,t149532),(8,t149533)])
theorem t110299_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,10,0,0,5,4] [] [] t110299 = true := by
  dsimp only [t110299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149530_ok,t149531_ok,t149532_ok,t149533_ok]
  decide +kernel
def t110298 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t110298_ok : checkTreeNode 12 85 11 [2,1,10,7,8,6,0,0,0,5,4] [] [] t110298 = true := by
  decide +kernel
def t110297 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110297_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,0,0,5,4] [10] [] t110297 = true := by
  decide +kernel
def t110296 : CertTree := (.branch false t149526 [(2,t149527),(3,t149528),(5,t149529)])
theorem t110296_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,10,7,5,4] [] [] t110296 = true := by
  dsimp only [t110296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149526_ok,t149527_ok,t149528_ok,t149529_ok]
  decide +kernel
def t110295 : CertTree := (.conflictDup 4 6 8 11)
theorem t110295_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,8,0,7,5,4] [] [] t110295 = true := by
  decide +kernel
def t110294 : CertTree := (.conflictDup 3 5 8 11)
theorem t110294_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,8,0,7,5,4] [] [] t110294 = true := by
  decide +kernel
def t110293 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t110293_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,8,0,7,5,4] [] [] t110293 = true := by
  decide +kernel
def t110292 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110292_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,0,7,5,4] [10] [] t110292 = true := by
  decide +kernel
def t110291 : CertTree := (.branch false t149522 [(2,t149523),(3,t149524),(6,t149525)])
theorem t110291_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,10,7,5,4] [] [] t110291 = true := by
  dsimp only [t110291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149522_ok,t149523_ok,t149524_ok,t149525_ok]
  decide +kernel
def t110290 : CertTree := (.branch false t149518 [(2,t149519),(3,t149520),(7,t149521)])
theorem t110290_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,10,0,7,5,4] [] [] t110290 = true := by
  dsimp only [t110290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149518_ok,t149519_ok,t149520_ok,t149521_ok]
  decide +kernel
def t110289 : CertTree := (.conflictDup 3 5 8 11)
theorem t110289_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,0,0,7,5,4] [] [] t110289 = true := by
  decide +kernel
def t110288 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t110288_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,0,0,7,5,4] [] [] t110288 = true := by
  decide +kernel
def t110287 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t110287_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,0,7,5,4] [10] [] t110287 = true := by
  decide +kernel
def t110286 : CertTree := (.branch false t149514 [(2,t149515),(5,t149516),(6,t149517)])
theorem t110286_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,10,7,5,4] [] [] t110286 = true := by
  dsimp only [t110286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149514_ok,t149515_ok,t149516_ok,t149517_ok]
  decide +kernel
def t110285 : CertTree := (.branch false t149510 [(2,t149511),(5,t149512),(7,t149513)])
theorem t110285_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,10,0,7,5,4] [] [] t110285 = true := by
  dsimp only [t110285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149510_ok,t149511_ok,t149512_ok,t149513_ok]
  decide +kernel
def t110284 : CertTree := (.conflictDup 4 6 8 11)
theorem t110284_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,0,0,7,5,4] [] [] t110284 = true := by
  decide +kernel
def t110283 : CertTree := (.dual 48 [(2,p 0xbae99062873103186),(1,p 0x5d34473143188),(2,p 0x5d14473143188),(3,p 0x2289e318a),(1,p 0x89e318c)] [])
theorem t110283_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,0,0,7,5,4] [] [] t110283 = true := by
  decide +kernel
def t110282 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t110282_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,0,7,5,4] [10] [] t110282 = true := by
  decide +kernel
def t110281 : CertTree := (.conflictDup 6 8 8 11)
theorem t110281_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,10,7,8,5,4] [] [] t110281 = true := by
  decide +kernel
def t110280 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t110280_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,0,7,8,5,4] [] [] t110280 = true := by
  decide +kernel
def t110279 : CertTree := (.branch false t149506 [(2,t149507),(5,t149508),(6,t149509)])
theorem t110279_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,0,7,8,5,4] [] [] t110279 = true := by
  dsimp only [t110279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149506_ok,t149507_ok,t149508_ok,t149509_ok]
  decide +kernel
def t110278 : CertTree := (.conflictDup 0 3 8 10)
theorem t110278_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,0,7,8,5,4] [] [] t110278 = true := by
  decide +kernel
def t110277 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t110277_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,0,7,8,5,4] [10] [] t110277 = true := by
  decide +kernel
def t110276 : CertTree := (.conflictDup 6 8 8 10)
theorem t110276_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,7,10,5,4] [] [] t110276 = true := by
  decide +kernel
def t110275 : CertTree := (.branch false t149502 [(2,t149503),(3,t149504),(8,t149505)])
theorem t110275_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,8,7,0,5,4] [] [] t110275 = true := by
  dsimp only [t110275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149502_ok,t149503_ok,t149504_ok,t149505_ok]
  decide +kernel
def t110274 : CertTree := (.branch false t149498 [(2,t149499),(5,t149500),(8,t149501)])
theorem t110274_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,8,7,0,5,4] [] [] t110274 = true := by
  dsimp only [t110274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149498_ok,t149499_ok,t149500_ok,t149501_ok]
  decide +kernel
def t110273 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t110273_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,8,7,0,5,4] [] [] t110273 = true := by
  decide +kernel
def t110272 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110272_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,7,0,5,4] [10] [] t110272 = true := by
  decide +kernel
def t110271 : CertTree := (.branch false t149494 [(2,t149495),(3,t149496),(6,t149497)])
theorem t110271_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,7,10,5,4] [] [] t110271 = true := by
  dsimp only [t110271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149494_ok,t149495_ok,t149496_ok,t149497_ok]
  decide +kernel
def t110270 : CertTree := (.branch false t149490 [(2,t149491),(3,t149492),(8,t149493)])
theorem t110270_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,10,7,0,5,4] [] [] t110270 = true := by
  dsimp only [t110270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149490_ok,t149491_ok,t149492_ok,t149493_ok]
  decide +kernel
def t110269 : CertTree := (.branch false t149486 [(2,t149487),(6,t149488),(8,t149489)])
theorem t110269_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,0,7,0,5,4] [] [] t110269 = true := by
  dsimp only [t110269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149486_ok,t149487_ok,t149488_ok,t149489_ok]
  decide +kernel
def t110268 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t110268_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,0,7,0,5,4] [] [] t110268 = true := by
  decide +kernel
def t110267 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110267_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,7,0,5,4] [10] [] t110267 = true := by
  decide +kernel
def t110266 : CertTree := (.branch false t149482 [(2,t149483),(5,t149484),(6,t149485)])
theorem t110266_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,7,10,5,4] [] [] t110266 = true := by
  dsimp only [t110266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149482_ok,t149483_ok,t149484_ok,t149485_ok]
  decide +kernel
def t110265 : CertTree := (.branch false t149478 [(2,t149479),(5,t149480),(8,t149481)])
theorem t110265_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,10,7,0,5,4] [] [] t110265 = true := by
  dsimp only [t110265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149478_ok,t149479_ok,t149480_ok,t149481_ok]
  decide +kernel
def t110264 : CertTree := (.branch false t149474 [(2,t149475),(6,t149476),(8,t149477)])
theorem t110264_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,0,7,0,5,4] [] [] t110264 = true := by
  dsimp only [t110264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149474_ok,t149475_ok,t149476_ok,t149477_ok]
  decide +kernel
def t110263 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t110263_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,0,7,0,5,4] [] [] t110263 = true := by
  decide +kernel
def t110262 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110262_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,7,0,5,4] [10] [] t110262 = true := by
  decide +kernel
def t72426 : CertTree := (.branch false t110327 [(2,t110328),(3,t110329),(6,t110330),(8,t110331)])
theorem t72426_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,0,8,0,5,4] [] [] t72426 = true := by
  dsimp only [t72426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110327_ok,t110328_ok,t110329_ok,t110330_ok,t110331_ok]
  decide +kernel
def t72425 : CertTree := (.branch false t110322 [(2,t110323),(3,t110324),(7,t110325),(8,t110326)])
theorem t72425_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,0,0,5,4] [] [] t72425 = true := by
  dsimp only [t72425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110322_ok,t110323_ok,t110324_ok,t110325_ok,t110326_ok]
  decide +kernel
def t72424 : CertTree := (.branch false t110317 [(2,t110318),(6,t110319),(7,t110320),(8,t110321)])
theorem t72424_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,0,0,5,4] [] [] t72424 = true := by
  dsimp only [t72424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110317_ok,t110318_ok,t110319_ok,t110320_ok,t110321_ok]
  decide +kernel
def t72423 : CertTree := (.branch false t110312 [(2,t110313),(4,t110314),(6,t110315),(7,t110316)])
theorem t72423_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,0,8,5,4] [] [] t72423 = true := by
  dsimp only [t72423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110312_ok,t110313_ok,t110314_ok,t110315_ok,t110316_ok]
  decide +kernel
def t72422 : CertTree := (.branch false t110307 [(2,t110308),(4,t110309),(6,t110310),(8,t110311)])
theorem t72422_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,8,0,5,4] [] [] t72422 = true := by
  dsimp only [t72422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110307_ok,t110308_ok,t110309_ok,t110310_ok,t110311_ok]
  decide +kernel
def t72421 : CertTree := (.branch false t110302 [(2,t110303),(4,t110304),(7,t110305),(8,t110306)])
theorem t72421_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,0,0,5,4] [] [] t72421 = true := by
  dsimp only [t72421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110302_ok,t110303_ok,t110304_ok,t110305_ok,t110306_ok]
  decide +kernel
def t72420 : CertTree := (.branch false t110297 [(2,t110298),(6,t110299),(7,t110300),(8,t110301)])
theorem t72420_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,0,0,5,4] [] [] t72420 = true := by
  dsimp only [t72420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110297_ok,t110298_ok,t110299_ok,t110300_ok,t110301_ok]
  decide +kernel
def t72419 : CertTree := (.branch false t110292 [(2,t110293),(3,t110294),(5,t110295),(7,t110296)])
theorem t72419_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,0,7,5,4] [] [] t72419 = true := by
  dsimp only [t72419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110292_ok,t110293_ok,t110294_ok,t110295_ok,t110296_ok]
  decide +kernel
def t72418 : CertTree := (.branch false t110287 [(2,t110288),(3,t110289),(6,t110290),(7,t110291)])
theorem t72418_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,0,7,5,4] [] [] t72418 = true := by
  dsimp only [t72418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110287_ok,t110288_ok,t110289_ok,t110290_ok,t110291_ok]
  decide +kernel
def t72417 : CertTree := (.branch false t110282 [(2,t110283),(5,t110284),(6,t110285),(7,t110286)])
theorem t72417_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,0,7,5,4] [] [] t72417 = true := by
  dsimp only [t72417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110282_ok,t110283_ok,t110284_ok,t110285_ok,t110286_ok]
  decide +kernel
def t72416 : CertTree := (.branch false t110277 [(2,t110278),(3,t110279),(5,t110280),(6,t110281)])
theorem t72416_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,0,7,8,5,4] [] [] t72416 = true := by
  dsimp only [t72416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110277_ok,t110278_ok,t110279_ok,t110280_ok,t110281_ok]
  decide +kernel
def t72415 : CertTree := (.branch false t110272 [(2,t110273),(3,t110274),(5,t110275),(8,t110276)])
theorem t72415_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,7,0,5,4] [] [] t72415 = true := by
  dsimp only [t72415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110272_ok,t110273_ok,t110274_ok,t110275_ok,t110276_ok]
  decide +kernel
def t72414 : CertTree := (.branch false t110267 [(2,t110268),(3,t110269),(6,t110270),(8,t110271)])
theorem t72414_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,7,0,5,4] [] [] t72414 = true := by
  dsimp only [t72414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110267_ok,t110268_ok,t110269_ok,t110270_ok,t110271_ok]
  decide +kernel
def t72413 : CertTree := (.branch false t110262 [(2,t110263),(5,t110264),(6,t110265),(8,t110266)])
theorem t72413_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,7,0,5,4] [] [] t72413 = true := by
  dsimp only [t72413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110262_ok,t110263_ok,t110264_ok,t110265_ok,t110266_ok]
  decide +kernel
def t38907 : CertTree := (.conflictDup 4 6 8 10)
theorem t38907_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,8,5,4] [] [] t38907 = true := by
  decide +kernel
def t38906 : CertTree := (.advance 9 11 t72426)
theorem t38906_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,8,0,5,4] [] [] t38906 = true := by
  dsimp only [t38906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72426_ok]
  decide +kernel
def t38905 : CertTree := (.advance 9 11 t72425)
theorem t38905_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,8,0,0,5,4] [] [] t38905 = true := by
  dsimp only [t38905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72425_ok]
  decide +kernel
def t38904 : CertTree := (.advance 9 11 t72424)
theorem t38904_ok : checkTreeNode 12 85 9 [2,1,0,8,7,6,0,0,0,5,4] [] [] t38904 = true := by
  dsimp only [t38904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72424_ok]
  decide +kernel
def t38903 : CertTree := (.conflictDup 1 3 9 11)
theorem t38903_ok : checkTreeNode 12 85 9 [2,1,8,0,7,6,0,0,0,5,4] [] [] t38903 = true := by
  decide +kernel
def t38902 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t38902_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,0,5,4] [8] [] t38902 = true := by
  decide +kernel
def t38901 : CertTree := (.advance 9 11 t72423)
theorem t38901_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,8,5,4] [] [] t38901 = true := by
  dsimp only [t38901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72423_ok]
  decide +kernel
def t38900 : CertTree := (.advance 9 11 t72422)
theorem t38900_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,8,0,5,4] [] [] t38900 = true := by
  dsimp only [t38900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72422_ok]
  decide +kernel
def t38899 : CertTree := (.advance 9 11 t72421)
theorem t38899_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,8,0,0,5,4] [] [] t38899 = true := by
  dsimp only [t38899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72421_ok]
  decide +kernel
def t38898 : CertTree := (.advance 9 11 t72420)
theorem t38898_ok : checkTreeNode 12 85 9 [2,1,0,7,8,6,0,0,0,5,4] [] [] t38898 = true := by
  dsimp only [t38898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72420_ok]
  decide +kernel
def t38897 : CertTree := (.conflictDup 1 3 9 11)
theorem t38897_ok : checkTreeNode 12 85 9 [2,1,8,7,0,6,0,0,0,5,4] [] [] t38897 = true := by
  decide +kernel
def t38896 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t38896_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,0,5,4] [8] [] t38896 = true := by
  decide +kernel
def t38895 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t38895_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,8,7,5,4] [] [] t38895 = true := by
  decide +kernel
def t38894 : CertTree := (.advance 9 11 t72419)
theorem t38894_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,0,7,5,4] [] [] t38894 = true := by
  dsimp only [t38894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72419_ok]
  decide +kernel
def t38893 : CertTree := (.advance 9 11 t72418)
theorem t38893_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,0,7,5,4] [] [] t38893 = true := by
  dsimp only [t38893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72418_ok]
  decide +kernel
def t38892 : CertTree := (.advance 9 11 t72417)
theorem t38892_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,0,7,5,4] [] [] t38892 = true := by
  dsimp only [t38892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72417_ok]
  decide +kernel
def t38891 : CertTree := (.conflictDup 1 3 9 11)
theorem t38891_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,0,7,5,4] [] [] t38891 = true := by
  decide +kernel
def t38890 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t38890_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,0,7,5,4] [8] [] t38890 = true := by
  decide +kernel
def t38889 : CertTree := (.advance 9 11 t72416)
theorem t38889_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,7,8,5,4] [] [] t38889 = true := by
  dsimp only [t38889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72416_ok]
  decide +kernel
def t38888 : CertTree := (.advance 9 11 t72415)
theorem t38888_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,7,0,5,4] [] [] t38888 = true := by
  dsimp only [t38888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72415_ok]
  decide +kernel
def t38887 : CertTree := (.advance 9 11 t72414)
theorem t38887_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,7,0,5,4] [] [] t38887 = true := by
  dsimp only [t38887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72414_ok]
  decide +kernel
def t38886 : CertTree := (.advance 9 11 t72413)
theorem t38886_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,7,0,5,4] [] [] t38886 = true := by
  dsimp only [t38886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72413_ok]
  decide +kernel
def t38885 : CertTree := (.conflictDup 1 3 9 11)
theorem t38885_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,7,0,5,4] [] [] t38885 = true := by
  decide +kernel
def t38884 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38884_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,7,0,5,4] [8] [] t38884 = true := by
  decide +kernel
def t19312 : CertTree := (.branch false t38902 [(2,t38903),(3,t38904),(6,t38905),(7,t38906),(8,t38907)])
theorem t19312_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,0,0,0,5,4] [] [] t19312 = true := by
  dsimp only [t19312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38902_ok,t38903_ok,t38904_ok,t38905_ok,t38906_ok,t38907_ok]
  decide +kernel
def t19311 : CertTree := (.branch false t38896 [(2,t38897),(4,t38898),(6,t38899),(7,t38900),(8,t38901)])
theorem t19311_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,0,0,0,5,4] [] [] t19311 = true := by
  dsimp only [t19311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38896_ok,t38897_ok,t38898_ok,t38899_ok,t38900_ok,t38901_ok]
  decide +kernel
def t19310 : CertTree := (.dual 10000 [(476,p 0x175d120e61e68841842082102),(476,p 0x174cf1ce61a48841842082102),(953,p 0x5d31ce71a2108),(476,p 0x5d11ce71a2108),(3809,p 0x111ce7162108)] [])
theorem t19310_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,0,0,0,5,4] [] [] t19310 = true := by
  decide +kernel
def t19309 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t19309_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,0,5,4] [7] [] t19309 = true := by
  decide +kernel
def t19308 : CertTree := (.branch false t38890 [(2,t38891),(3,t38892),(5,t38893),(6,t38894),(7,t38895)])
theorem t19308_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,7,5,4] [] [] t19308 = true := by
  dsimp only [t19308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38890_ok,t38891_ok,t38892_ok,t38893_ok,t38894_ok,t38895_ok]
  decide +kernel
def t19307 : CertTree := (.branch false t38884 [(2,t38885),(3,t38886),(5,t38887),(6,t38888),(8,t38889)])
theorem t19307_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,7,0,5,4] [] [] t19307 = true := by
  dsimp only [t19307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38884_ok,t38885_ok,t38886_ok,t38887_ok,t38888_ok,t38889_ok]
  decide +kernel
end Pure12L85
