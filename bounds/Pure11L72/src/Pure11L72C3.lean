import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157840 : CertTree := (.conflictDup 1 3 7 10)
theorem t157840_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,2,3,11,4] [] [] t157840 = true := by
  decide +kernel
def t157839 : CertTree := (.conflictDup 3 5 5 7)
theorem t157839_ok : checkTreeNode 11 72 12 [1,8,10,7,6,11,2,3,0,4] [] [] t157839 = true := by
  decide +kernel
def t157838 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157838_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,2,3,0,4] [11] [] t157838 = true := by
  decide +kernel
def t157837 : CertTree := (.conflictDup 3 5 8 10)
theorem t157837_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,2,3,11,4] [] [] t157837 = true := by
  decide +kernel
def t157836 : CertTree := (.conflictDup 2 4 4 7)
theorem t157836_ok : checkTreeNode 11 72 12 [1,7,10,9,6,11,2,3,0,4] [] [] t157836 = true := by
  decide +kernel
def t157835 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157835_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,2,3,0,4] [11] [] t157835 = true := by
  decide +kernel
def t157834 : CertTree := (.conflictDup 1 3 7 10)
theorem t157834_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,2,3,11,4] [] [] t157834 = true := by
  decide +kernel
def t157833 : CertTree := (.conflictDup 2 4 5 8)
theorem t157833_ok : checkTreeNode 11 72 12 [1,8,10,6,7,11,2,3,0,4] [] [] t157833 = true := by
  decide +kernel
def t157832 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157832_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,2,3,0,4] [11] [] t157832 = true := by
  decide +kernel
def t157831 : CertTree := (.conflictDup 3 5 8 10)
theorem t157831_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,2,3,11,4] [] [] t157831 = true := by
  decide +kernel
def t157830 : CertTree := (.conflictDup 2 4 5 8)
theorem t157830_ok : checkTreeNode 11 72 12 [1,7,10,6,9,11,2,3,0,4] [] [] t157830 = true := by
  decide +kernel
def t157829 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157829_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,2,3,0,4] [11] [] t157829 = true := by
  decide +kernel
def t157828 : CertTree := (.conflictDup 1 3 8 10)
theorem t157828_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,2,3,11,4] [] [] t157828 = true := by
  decide +kernel
def t157827 : CertTree := (.conflictDup 0 3 5 8)
theorem t157827_ok : checkTreeNode 11 72 12 [1,6,9,10,8,11,2,3,0,4] [] [] t157827 = true := by
  decide +kernel
def t157826 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157826_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,2,3,0,4] [11] [] t157826 = true := by
  decide +kernel
def t157825 : CertTree := (.conflictDup 1 3 8 10)
theorem t157825_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,2,3,11,4] [] [] t157825 = true := by
  decide +kernel
def t157824 : CertTree := (.conflictDup 0 3 5 8)
theorem t157824_ok : checkTreeNode 11 72 12 [1,6,9,8,10,11,2,3,0,4] [] [] t157824 = true := by
  decide +kernel
def t157823 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t157823_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,2,3,0,4] [11] [] t157823 = true := by
  decide +kernel
def t120891 : CertTree := (.conflictDup 3 5 7 9)
theorem t120891_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,2,3,10,4] [] [] t120891 = true := by
  decide +kernel
def t120890 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t120890_ok : checkTreeNode 11 72 11 [1,8,0,7,6,10,2,3,0,4] [] [] t120890 = true := by
  decide +kernel
def t120889 : CertTree := (.branch false t157838 [(5,t157839),(8,t157840)])
theorem t120889_ok : checkTreeNode 11 72 11 [1,8,10,7,6,0,2,3,0,4] [] [] t120889 = true := by
  dsimp only [t120889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157838_ok,t157839_ok,t157840_ok]
  decide +kernel
def t120888 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120888_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,2,3,0,4] [10] [] t120888 = true := by
  decide +kernel
def t120887 : CertTree := (.conflictDup 3 5 6 9)
theorem t120887_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,2,3,10,4] [] [] t120887 = true := by
  decide +kernel
def t120886 : CertTree := (.conflictDup 3 5 5 8)
theorem t120886_ok : checkTreeNode 11 72 11 [1,7,0,9,6,10,2,3,0,4] [] [] t120886 = true := by
  decide +kernel
def t120885 : CertTree := (.branch false t157835 [(5,t157836),(8,t157837)])
theorem t120885_ok : checkTreeNode 11 72 11 [1,7,10,9,6,0,2,3,0,4] [] [] t120885 = true := by
  dsimp only [t120885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157835_ok,t157836_ok,t157837_ok]
  decide +kernel
def t120884 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120884_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,2,3,0,4] [10] [] t120884 = true := by
  decide +kernel
def t120883 : CertTree := (.conflictDup 0 3 7 10)
theorem t120883_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,2,3,10,4] [] [] t120883 = true := by
  decide +kernel
def t120882 : CertTree := (.conflictDup 1 3 4 6)
theorem t120882_ok : checkTreeNode 11 72 11 [1,7,9,0,6,10,2,3,0,4] [] [] t120882 = true := by
  decide +kernel
def t120881 : CertTree := (.conflictDup 1 3 3 5)
theorem t120881_ok : checkTreeNode 11 72 11 [1,7,9,10,6,0,2,3,0,4] [] [] t120881 = true := by
  decide +kernel
def t120880 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120880_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,2,3,0,4] [10] [] t120880 = true := by
  decide +kernel
def t120879 : CertTree := (.conflictDup 3 5 7 9)
theorem t120879_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,2,3,10,4] [] [] t120879 = true := by
  decide +kernel
def t120878 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c24418820c2)] [])
theorem t120878_ok : checkTreeNode 11 72 11 [1,8,0,6,7,10,2,3,0,4] [] [] t120878 = true := by
  decide +kernel
def t120877 : CertTree := (.branch false t157832 [(5,t157833),(8,t157834)])
theorem t120877_ok : checkTreeNode 11 72 11 [1,8,10,6,7,0,2,3,0,4] [] [] t120877 = true := by
  dsimp only [t120877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157832_ok,t157833_ok,t157834_ok]
  decide +kernel
def t120876 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120876_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,2,3,0,4] [10] [] t120876 = true := by
  decide +kernel
def t120875 : CertTree := (.conflictDup 3 5 6 9)
theorem t120875_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,2,3,10,4] [] [] t120875 = true := by
  decide +kernel
def t120874 : CertTree := (.conflictDup 3 5 5 8)
theorem t120874_ok : checkTreeNode 11 72 11 [1,7,0,6,9,10,2,3,0,4] [] [] t120874 = true := by
  decide +kernel
def t120873 : CertTree := (.branch false t157829 [(5,t157830),(8,t157831)])
theorem t120873_ok : checkTreeNode 11 72 11 [1,7,10,6,9,0,2,3,0,4] [] [] t120873 = true := by
  dsimp only [t120873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157829_ok,t157830_ok,t157831_ok]
  decide +kernel
def t120872 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120872_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,2,3,0,4] [10] [] t120872 = true := by
  decide +kernel
def t120871 : CertTree := (.conflictDup 0 3 7 10)
theorem t120871_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,2,3,10,4] [] [] t120871 = true := by
  decide +kernel
def t120870 : CertTree := (.conflictDup 2 4 5 8)
theorem t120870_ok : checkTreeNode 11 72 11 [1,7,9,6,0,10,2,3,0,4] [] [] t120870 = true := by
  decide +kernel
def t120869 : CertTree := (.conflictDup 1 3 3 5)
theorem t120869_ok : checkTreeNode 11 72 11 [1,7,9,6,10,0,2,3,0,4] [] [] t120869 = true := by
  decide +kernel
def t120868 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t120868_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,2,3,0,4] [10] [] t120868 = true := by
  decide +kernel
def t120867 : CertTree := (.conflictDup 3 5 7 10)
theorem t120867_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,2,3,10,4] [] [] t120867 = true := by
  decide +kernel
def t120866 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t120866_ok : checkTreeNode 11 72 11 [1,6,0,9,8,10,2,3,0,4] [] [] t120866 = true := by
  decide +kernel
def t120865 : CertTree := (.conflictDup 0 3 3 5)
theorem t120865_ok : checkTreeNode 11 72 11 [1,6,10,9,8,0,2,3,0,4] [] [] t120865 = true := by
  decide +kernel
def t120864 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120864_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,2,3,0,4] [10] [] t120864 = true := by
  decide +kernel
def t120863 : CertTree := (.conflictDup 1 3 6 9)
theorem t120863_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,2,3,10,4] [] [] t120863 = true := by
  decide +kernel
def t120862 : CertTree := (.conflictDup 1 3 5 8)
theorem t120862_ok : checkTreeNode 11 72 11 [1,6,9,0,8,10,2,3,0,4] [] [] t120862 = true := by
  decide +kernel
def t120861 : CertTree := (.branch false t157826 [(5,t157827),(8,t157828)])
theorem t120861_ok : checkTreeNode 11 72 11 [1,6,9,10,8,0,2,3,0,4] [] [] t120861 = true := by
  dsimp only [t120861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157826_ok,t157827_ok,t157828_ok]
  decide +kernel
def t120860 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t120860_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,2,3,0,4] [10] [] t120860 = true := by
  decide +kernel
def t120859 : CertTree := (.conflictDup 3 5 7 10)
theorem t120859_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,2,3,10,4] [] [] t120859 = true := by
  decide +kernel
def t120858 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t120858_ok : checkTreeNode 11 72 11 [1,6,0,8,9,10,2,3,0,4] [] [] t120858 = true := by
  decide +kernel
def t120857 : CertTree := (.conflictDup 0 3 3 5)
theorem t120857_ok : checkTreeNode 11 72 11 [1,6,10,8,9,0,2,3,0,4] [] [] t120857 = true := by
  decide +kernel
def t120856 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120856_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,2,3,0,4] [10] [] t120856 = true := by
  decide +kernel
def t120855 : CertTree := (.conflictDup 2 4 7 10)
theorem t120855_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,2,3,10,4] [] [] t120855 = true := by
  decide +kernel
def t120854 : CertTree := (.conflictDup 1 3 5 8)
theorem t120854_ok : checkTreeNode 11 72 11 [1,6,9,8,0,10,2,3,0,4] [] [] t120854 = true := by
  decide +kernel
def t120853 : CertTree := (.branch false t157823 [(5,t157824),(8,t157825)])
theorem t120853_ok : checkTreeNode 11 72 11 [1,6,9,8,10,0,2,3,0,4] [] [] t120853 = true := by
  dsimp only [t120853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157823_ok,t157824_ok,t157825_ok]
  decide +kernel
def t120852 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t120852_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,2,3,0,4] [10] [] t120852 = true := by
  decide +kernel
def t82331 : CertTree := (.branch false t120888 [(2,t120889),(5,t120890),(8,t120891)])
theorem t82331_ok : checkTreeNode 11 72 10 [1,8,0,7,6,0,2,3,0,4] [] [] t82331 = true := by
  dsimp only [t82331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120888_ok,t120889_ok,t120890_ok,t120891_ok]
  decide +kernel
def t82330 : CertTree := (.dual 11 [(1,p 0x88e628b24318818c2),(1,p 0x10630b24318818c2),(1,p 0x10630b1c318818c2)] [])
theorem t82330_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,2,3,9,4] [] [] t82330 = true := by
  decide +kernel
def t82329 : CertTree := (.dual 13 [(1,p 0x2a5250292712930f2c418820c2),(1,p 0x15292814938b24418820c2)] [])
theorem t82329_ok : checkTreeNode 11 72 10 [1,7,0,0,6,9,2,3,0,4] [] [] t82329 = true := by
  decide +kernel
def t82328 : CertTree := (.branch false t120884 [(2,t120885),(5,t120886),(8,t120887)])
theorem t82328_ok : checkTreeNode 11 72 10 [1,7,0,9,6,0,2,3,0,4] [] [] t82328 = true := by
  dsimp only [t82328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120884_ok,t120885_ok,t120886_ok,t120887_ok]
  decide +kernel
def t82327 : CertTree := (.branch false t120880 [(3,t120881),(5,t120882),(8,t120883)])
theorem t82327_ok : checkTreeNode 11 72 10 [1,7,9,0,6,0,2,3,0,4] [] [] t82327 = true := by
  dsimp only [t82327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120880_ok,t120881_ok,t120882_ok,t120883_ok]
  decide +kernel
def t82326 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t82326_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,2,3,0,4] [9] [] t82326 = true := by
  decide +kernel
def t82325 : CertTree := (.branch false t120876 [(2,t120877),(5,t120878),(8,t120879)])
theorem t82325_ok : checkTreeNode 11 72 10 [1,8,0,6,7,0,2,3,0,4] [] [] t82325 = true := by
  dsimp only [t82325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120876_ok,t120877_ok,t120878_ok,t120879_ok]
  decide +kernel
def t82324 : CertTree := (.dual 9 [(2,p 0x896294824318818c2),(1,p 0x112c529018c6)] [])
theorem t82324_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,2,3,9,4] [] [] t82324 = true := by
  decide +kernel
def t82323 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t82323_ok : checkTreeNode 11 72 10 [1,7,0,6,0,9,2,3,0,4] [] [] t82323 = true := by
  decide +kernel
def t82322 : CertTree := (.branch false t120872 [(2,t120873),(5,t120874),(8,t120875)])
theorem t82322_ok : checkTreeNode 11 72 10 [1,7,0,6,9,0,2,3,0,4] [] [] t82322 = true := by
  dsimp only [t82322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120872_ok,t120873_ok,t120874_ok,t120875_ok]
  decide +kernel
def t82321 : CertTree := (.branch false t120868 [(4,t120869),(5,t120870),(8,t120871)])
theorem t82321_ok : checkTreeNode 11 72 10 [1,7,9,6,0,0,2,3,0,4] [] [] t82321 = true := by
  dsimp only [t82321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120868_ok,t120869_ok,t120870_ok,t120871_ok]
  decide +kernel
def t82320 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t82320_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,2,3,0,4] [9] [] t82320 = true := by
  decide +kernel
def t82319 : CertTree := (.dual 11 [(1,p 0x88e628b24318818c2),(1,p 0x10630b24318818c2),(1,p 0x10630b1c318818c2)] [])
theorem t82319_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,2,3,9,4] [] [] t82319 = true := by
  decide +kernel
def t82318 : CertTree := (.dual 13 [(1,p 0x2a5250292712930f2c418820c2),(1,p 0x15292814938b24418820c2)] [])
theorem t82318_ok : checkTreeNode 11 72 10 [1,6,0,0,8,9,2,3,0,4] [] [] t82318 = true := by
  decide +kernel
def t82317 : CertTree := (.branch false t120864 [(2,t120865),(5,t120866),(8,t120867)])
theorem t82317_ok : checkTreeNode 11 72 10 [1,6,0,9,8,0,2,3,0,4] [] [] t82317 = true := by
  dsimp only [t82317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120864_ok,t120865_ok,t120866_ok,t120867_ok]
  decide +kernel
def t82316 : CertTree := (.branch false t120860 [(3,t120861),(5,t120862),(8,t120863)])
theorem t82316_ok : checkTreeNode 11 72 10 [1,6,9,0,8,0,2,3,0,4] [] [] t82316 = true := by
  dsimp only [t82316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120860_ok,t120861_ok,t120862_ok,t120863_ok]
  decide +kernel
def t82315 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t82315_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,2,3,0,4] [9] [] t82315 = true := by
  decide +kernel
def t82314 : CertTree := (.dual 9 [(2,p 0x896294824318818c2),(1,p 0x112c529018c6)] [])
theorem t82314_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,2,3,9,4] [] [] t82314 = true := by
  decide +kernel
def t82313 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t82313_ok : checkTreeNode 11 72 10 [1,6,0,8,0,9,2,3,0,4] [] [] t82313 = true := by
  decide +kernel
def t82312 : CertTree := (.branch false t120856 [(2,t120857),(5,t120858),(8,t120859)])
theorem t82312_ok : checkTreeNode 11 72 10 [1,6,0,8,9,0,2,3,0,4] [] [] t82312 = true := by
  dsimp only [t82312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120856_ok,t120857_ok,t120858_ok,t120859_ok]
  decide +kernel
def t82311 : CertTree := (.branch false t120852 [(4,t120853),(5,t120854),(8,t120855)])
theorem t82311_ok : checkTreeNode 11 72 10 [1,6,9,8,0,0,2,3,0,4] [] [] t82311 = true := by
  dsimp only [t82311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120852_ok,t120853_ok,t120854_ok,t120855_ok]
  decide +kernel
def t82310 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t82310_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,2,3,0,4] [9] [] t82310 = true := by
  decide +kernel
def t48478 : CertTree := (.conflictDup 3 5 6 9)
theorem t48478_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,2,3,8,4] [] [] t48478 = true := by
  decide +kernel
def t48477 : CertTree := (.conflictDup 3 5 5 8)
theorem t48477_ok : checkTreeNode 11 72 9 [1,0,0,7,6,8,2,3,0,4] [] [] t48477 = true := by
  decide +kernel
def t48476 : CertTree := (.dual 10002 [(833,p 0x2a5250292722418a18c4122082),(834,p 0x1529281493911cc5122082)] [])
theorem t48476_ok : checkTreeNode 11 72 9 [1,0,8,7,6,0,2,3,0,4] [] [] t48476 = true := by
  decide +kernel
def t48475 : CertTree := (.advance 0 2 t82331)
theorem t48475_ok : checkTreeNode 11 72 9 [1,8,0,7,6,0,2,3,0,4] [] [] t48475 = true := by
  dsimp only [t48475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82331_ok]
  decide +kernel
def t48474 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48474_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,2,3,0,4] [8] [] t48474 = true := by
  decide +kernel
def t48473 : CertTree := (.branch false t82326 [(2,t82327),(3,t82328),(5,t82329),(8,t82330)])
theorem t48473_ok : checkTreeNode 11 72 9 [1,7,0,0,6,0,2,3,0,4] [] [] t48473 = true := by
  dsimp only [t48473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82326_ok,t82327_ok,t82328_ok,t82329_ok,t82330_ok]
  decide +kernel
def t48472 : CertTree := (.conflictDup 3 5 6 9)
theorem t48472_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,2,3,8,4] [] [] t48472 = true := by
  decide +kernel
def t48471 : CertTree := (.conflictDup 3 5 5 8)
theorem t48471_ok : checkTreeNode 11 72 9 [1,0,0,6,7,8,2,3,0,4] [] [] t48471 = true := by
  decide +kernel
def t48470 : CertTree := (.dual 10002 [(833,p 0x2a5250292722418a18c4122082),(834,p 0x1529281493911cc5122082)] [])
theorem t48470_ok : checkTreeNode 11 72 9 [1,0,8,6,7,0,2,3,0,4] [] [] t48470 = true := by
  decide +kernel
def t48469 : CertTree := (.advance 0 2 t82325)
theorem t48469_ok : checkTreeNode 11 72 9 [1,8,0,6,7,0,2,3,0,4] [] [] t48469 = true := by
  dsimp only [t48469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82325_ok]
  decide +kernel
def t48468 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48468_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,2,3,0,4] [8] [] t48468 = true := by
  decide +kernel
def t48467 : CertTree := (.branch false t82320 [(2,t82321),(4,t82322),(5,t82323),(8,t82324)])
theorem t48467_ok : checkTreeNode 11 72 9 [1,7,0,6,0,0,2,3,0,4] [] [] t48467 = true := by
  dsimp only [t48467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82320_ok,t82321_ok,t82322_ok,t82323_ok,t82324_ok]
  decide +kernel
def t48466 : CertTree := (.dual 4 [(1,p 0x1134b24318818c2),(1,p 0x162108)] [])
theorem t48466_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,2,3,8,4] [] [] t48466 = true := by
  decide +kernel
def t48465 : CertTree := (.dual 9999 [(690,p 0xa94940a49c4a4c44f2c418820c2),(689,p 0xa94940a49c4a4c44d24418820c2),(345,p 0x4a522c91c318818c2)] [])
theorem t48465_ok : checkTreeNode 11 72 9 [1,6,0,0,0,8,2,3,0,4] [] [] t48465 = true := by
  decide +kernel
def t48464 : CertTree := (.branch false t82315 [(2,t82316),(3,t82317),(5,t82318),(8,t82319)])
theorem t48464_ok : checkTreeNode 11 72 9 [1,6,0,0,8,0,2,3,0,4] [] [] t48464 = true := by
  dsimp only [t48464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82315_ok,t82316_ok,t82317_ok,t82318_ok,t82319_ok]
  decide +kernel
def t48463 : CertTree := (.branch false t82310 [(2,t82311),(4,t82312),(5,t82313),(8,t82314)])
theorem t48463_ok : checkTreeNode 11 72 9 [1,6,0,8,0,0,2,3,0,4] [] [] t48463 = true := by
  dsimp only [t48463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82310_ok,t82311_ok,t82312_ok,t82313_ok,t82314_ok]
  decide +kernel
def t48462 : CertTree := (.dual 6 [(1,p 0xa94940a49c8a258a41842082102)] [])
theorem t48462_ok : checkTreeNode 11 72 9 [1,6,8,0,0,0,2,3,0,4] [] [] t48462 = true := by
  decide +kernel
def t48461 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t48461_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,2,3,0,4] [8] [] t48461 = true := by
  decide +kernel
def t24474 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t24474_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,2,3,7,4] [] [] t24474 = true := by
  decide +kernel
def t24473 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t24473_ok : checkTreeNode 11 72 8 [1,0,0,0,6,7,2,3,0,4] [] [] t24473 = true := by
  decide +kernel
def t24472 : CertTree := (.branch false t48474 [(1,t48475),(2,t48476),(5,t48477),(8,t48478)])
theorem t24472_ok : checkTreeNode 11 72 8 [1,0,0,7,6,0,2,3,0,4] [] [] t24472 = true := by
  dsimp only [t24472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48474_ok,t48475_ok,t48476_ok,t48477_ok,t48478_ok]
  decide +kernel
def t24471 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t24471_ok : checkTreeNode 11 72 8 [1,0,7,0,6,0,2,3,0,4] [] [] t24471 = true := by
  decide +kernel
def t24470 : CertTree := (.advance 0 2 t48473)
theorem t24470_ok : checkTreeNode 11 72 8 [1,7,0,0,6,0,2,3,0,4] [] [] t24470 = true := by
  dsimp only [t24470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48473_ok]
  decide +kernel
def t24469 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t24469_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,2,3,0,4] [7] [] t24469 = true := by
  decide +kernel
def t24468 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t24468_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,2,3,7,4] [] [] t24468 = true := by
  decide +kernel
def t24467 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t24467_ok : checkTreeNode 11 72 8 [1,0,0,6,0,7,2,3,0,4] [] [] t24467 = true := by
  decide +kernel
def t24466 : CertTree := (.branch false t48468 [(1,t48469),(2,t48470),(5,t48471),(8,t48472)])
theorem t24466_ok : checkTreeNode 11 72 8 [1,0,0,6,7,0,2,3,0,4] [] [] t24466 = true := by
  dsimp only [t24466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48468_ok,t48469_ok,t48470_ok,t48471_ok,t48472_ok]
  decide +kernel
def t24465 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t24465_ok : checkTreeNode 11 72 8 [1,0,7,6,0,0,2,3,0,4] [] [] t24465 = true := by
  decide +kernel
def t24464 : CertTree := (.advance 0 2 t48467)
theorem t24464_ok : checkTreeNode 11 72 8 [1,7,0,6,0,0,2,3,0,4] [] [] t24464 = true := by
  dsimp only [t24464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48467_ok]
  decide +kernel
def t24463 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t24463_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,2,3,0,4] [7] [] t24463 = true := by
  decide +kernel
def t24462 : CertTree := (.branch false t48461 [(2,t48462),(3,t48463),(4,t48464),(5,t48465),(8,t48466)])
theorem t24462_ok : checkTreeNode 11 72 8 [1,6,0,0,0,0,2,3,0,4] [] [] t24462 = true := by
  dsimp only [t24462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48461_ok,t48462_ok,t48463_ok,t48464_ok,t48465_ok,t48466_ok]
  decide +kernel
def t9786 : CertTree := (.dual 10000 [(833,p 0x2279658e1882),(834,p 0x1e69648e1882),(833,p 0x1e59648a1082),(833,p 0x1e59638a1082)] [])
theorem t9786_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,2,3,6,4] [] [] t9786 = true := by
  decide +kernel
def t9785 : CertTree := (.dual 5000 [(156,p 0x15292814938a49889e6962882),(469,p 0x15292814938a49889e4922082)] [])
theorem t9785_ok : checkTreeNode 11 72 7 [1,0,0,0,0,6,2,3,0,4] [] [] t9785 = true := by
  decide +kernel
def t9784 : CertTree := (.branch false t24469 [(1,t24470),(2,t24471),(3,t24472),(5,t24473),(8,t24474)])
theorem t9784_ok : checkTreeNode 11 72 7 [1,0,0,0,6,0,2,3,0,4] [] [] t9784 = true := by
  dsimp only [t9784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24469_ok,t24470_ok,t24471_ok,t24472_ok,t24473_ok,t24474_ok]
  decide +kernel
def t9783 : CertTree := (.branch false t24463 [(1,t24464),(2,t24465),(4,t24466),(5,t24467),(8,t24468)])
theorem t9783_ok : checkTreeNode 11 72 7 [1,0,0,6,0,0,2,3,0,4] [] [] t9783 = true := by
  dsimp only [t9783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24463_ok,t24464_ok,t24465_ok,t24466_ok,t24467_ok,t24468_ok]
  decide +kernel
def t9782 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t9782_ok : checkTreeNode 11 72 7 [1,0,6,0,0,0,2,3,0,4] [] [] t9782 = true := by
  decide +kernel
def t9781 : CertTree := (.advance 0 2 t24462)
theorem t9781_ok : checkTreeNode 11 72 7 [1,6,0,0,0,0,2,3,0,4] [] [] t9781 = true := by
  dsimp only [t9781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24462_ok]
  decide +kernel
def t9780 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e6962882),(2,p 0x2a525029272279a5922082),(2,p 0x1529281e69638e1882),(1,p 0x525234b10840a1082)] [])
theorem t9780_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,2,3,0,4] [6] [] t9780 = true := by
  decide +kernel
def t3024 : CertTree := (.branch false t9780 [(1,t9781),(2,t9782),(3,t9783),(4,t9784),(5,t9785),(8,t9786)])
theorem t3024_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,2,3,0,4] [] [] t3024 = true := by
  dsimp only [t3024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9780_ok,t9781_ok,t9782_ok,t9783_ok,t9784_ok,t9785_ok,t9786_ok]
  decide +kernel
def t659 : CertTree := (.advance 6 8 t3024)
theorem t659_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,2,3,0,4] [] [] t659 = true := by
  dsimp only [t659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3024_ok]
  decide +kernel
def t658 : CertTree := (.dual 10001 [(833,p 0x54a524529029472279a5922082),(834,p 0x54a524529029472279658e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t658_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,2,3,4,0] [] [] t658 = true := by
  decide +kernel
def t657 : CertTree := (.dual 10000 [(227,p 0x555292814938a4988a26962882),(455,p 0x555292814938a4988a24922082),(227,p 0x555292814938a49889e4922082),(341,p 0x555292814938a49889a48e1882),(682,p 0x294a1238e1882)] [])
theorem t657_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,2,3,0,0] [] [] t657 = true := by
  decide +kernel
def t656 : CertTree := (.dual 10003 [(268,p 0x555292814939524c5225962882),(982,p 0x555292814939120c5165922082),(179,p 0x55529281493911cc51648e1882),(625,p 0x2a4a5210840a1082),(3392,p 0x5294)] [])
theorem t656_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,2,3,0,0] [] [] t656 = true := by
  decide +kernel
def t655 : CertTree := (.dual 10003 [(490,p 0x55529281493934472905922082),(883,p 0x55529281493913c62905922082),(98,p 0x55529281493912c529048e1882),(588,p 0x2a4a5214a50a1082),(98,p 0x1525290a1082),(3431,p 0x5294)] [])
theorem t655_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,2,3,0,0] [] [] t655 = true := by
  decide +kernel
def t654 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t654_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,2,3,0,0] [] [] t654 = true := by
  decide +kernel
def t653 : CertTree := (.conflictDup 0 2 6 8)
theorem t653_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,2,3,0,0] [] [] t653 = true := by
  decide +kernel
def t652 : CertTree := (.dual 30 [(1,p 0xaaa525029272a89e6962882),(2,p 0xaaa525029272279a5922082),(2,p 0x55529281e69638e1882),(1,p 0x2a525234b10840a1082),(9,p 0x5294)] [])
theorem t652_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,2,3,0,0] [4] [] t652 = true := by
  decide +kernel
def t103 : CertTree := (.dual 30 [(1,p 0x1554a4a0aaa89e6962882),(2,p 0x1554a4a0aa279a5922082),(2,p 0x1554a4a079e69638e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t103_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,0,2,0,0] [3] [] t103 = true := by
  decide +kernel
def t100 : CertTree := (.branch false t652 [(1,t653),(2,t654),(3,t655),(4,t656),(5,t657),(8,t658),(9,t659)])
theorem t100_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,2,3,0,0] [] [] t100 = true := by
  dsimp only [t100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t652_ok,t653_ok,t654_ok,t655_ok,t656_ok,t657_ok,t658_ok,t659_ok]
  decide +kernel
end Pure11L72
