import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211253 : CertTree := (.conflictDup 0 5 7 11)
theorem t211253_ok : checkTreeNode 12 85 21 [1,6,9,12,5,14,4,20,2,8,3] [] [] t211253 = true := by
  decide +kernel
def t211252 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211252_ok : checkTreeNode 12 85 21 [1,6,9,12,5,14,4,0,2,8,3] [20] [] t211252 = true := by
  decide +kernel
def t211225 : CertTree := (.branch false t211252 [(7,t211253)])
theorem t211225_ok : checkTreeNode 12 85 20 [1,6,9,12,5,14,4,0,2,8,3] [] [] t211225 = true := by
  dsimp only [t211225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211252_ok,t211253_ok]
  decide +kernel
def t211146 : CertTree := (.advance 4 6 t211225)
theorem t211146_ok : checkTreeNode 12 85 19 [1,6,9,12,5,14,4,0,2,8,3] [] [] t211146 = true := by
  dsimp only [t211146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211225_ok]
  decide +kernel
def t210965 : CertTree := (.advance 5 7 t211146)
theorem t210965_ok : checkTreeNode 12 85 18 [1,6,9,12,5,14,4,0,2,8,3] [] [] t210965 = true := by
  dsimp only [t210965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211146_ok]
  decide +kernel
def t210336 : CertTree := (.advance 3 5 t210965)
theorem t210336_ok : checkTreeNode 12 85 17 [1,6,9,12,5,14,4,0,2,8,3] [] [] t210336 = true := by
  dsimp only [t210336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210965_ok]
  decide +kernel
def t208717 : CertTree := (.conflictDup 4 6 7 9)
theorem t208717_ok : checkTreeNode 12 85 16 [1,6,0,9,5,12,4,15,2,8,3] [] [] t208717 = true := by
  decide +kernel
def t208716 : CertTree := (.conflictDup 1 3 4 7)
theorem t208716_ok : checkTreeNode 12 85 16 [1,6,15,9,5,12,4,0,2,8,3] [] [] t208716 = true := by
  decide +kernel
def t208715 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208715_ok : checkTreeNode 12 85 16 [1,6,0,9,5,12,4,0,2,8,3] [15] [] t208715 = true := by
  decide +kernel
def t208714 : CertTree := (.conflictDup 0 4 7 11)
theorem t208714_ok : checkTreeNode 12 85 16 [1,6,12,9,5,0,4,15,2,8,3] [] [] t208714 = true := by
  decide +kernel
def t208713 : CertTree := (.conflictDup 0 3 5 7)
theorem t208713_ok : checkTreeNode 12 85 16 [1,6,12,9,5,15,4,0,2,8,3] [] [] t208713 = true := by
  decide +kernel
def t208712 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t208712_ok : checkTreeNode 12 85 16 [1,6,12,9,5,0,4,0,2,8,3] [15] [] t208712 = true := by
  decide +kernel
def t208711 : CertTree := (.advance 0 3 t210336)
theorem t208711_ok : checkTreeNode 12 85 16 [1,6,9,12,5,14,4,0,2,8,3] [] [] t208711 = true := by
  dsimp only [t208711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210336_ok]
  decide +kernel
def t208710 : CertTree := (.conflictDup 4 6 6 8)
theorem t208710_ok : checkTreeNode 12 85 16 [1,7,0,5,13,6,4,15,2,9,3] [] [] t208710 = true := by
  decide +kernel
def t208709 : CertTree := (.conflictDup 0 3 4 7)
theorem t208709_ok : checkTreeNode 12 85 16 [1,7,15,5,13,6,4,0,2,9,3] [] [] t208709 = true := by
  decide +kernel
def t208708 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208708_ok : checkTreeNode 12 85 16 [1,7,0,5,13,6,4,0,2,9,3] [15] [] t208708 = true := by
  decide +kernel
def t208707 : CertTree := (.conflictDup 0 4 7 10)
theorem t208707_ok : checkTreeNode 12 85 16 [1,7,13,5,0,6,4,15,2,9,3] [] [] t208707 = true := by
  decide +kernel
def t208706 : CertTree := (.conflictDup 1 4 4 7)
theorem t208706_ok : checkTreeNode 12 85 16 [1,7,13,5,15,6,4,0,2,9,3] [] [] t208706 = true := by
  decide +kernel
def t208705 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208705_ok : checkTreeNode 12 85 16 [1,7,13,5,0,6,4,0,2,9,3] [15] [] t208705 = true := by
  decide +kernel
def t208704 : CertTree := (.conflictDup 4 7 7 10)
theorem t208704_ok : checkTreeNode 12 85 16 [1,6,0,5,9,12,4,15,2,8,3] [] [] t208704 = true := by
  decide +kernel
def t208703 : CertTree := (.conflictDup 1 3 4 6)
theorem t208703_ok : checkTreeNode 12 85 16 [1,6,15,5,9,12,4,0,2,8,3] [] [] t208703 = true := by
  decide +kernel
def t208702 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208702_ok : checkTreeNode 12 85 16 [1,6,0,5,9,12,4,0,2,8,3] [15] [] t208702 = true := by
  decide +kernel
def t203103 : CertTree := (.branch false t208715 [(2,t208716),(7,t208717)])
theorem t203103_ok : checkTreeNode 12 85 15 [1,6,0,9,5,12,4,0,2,8,3] [] [] t203103 = true := by
  dsimp only [t203103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208715_ok,t208716_ok,t208717_ok]
  decide +kernel
def t203102 : CertTree := (.branch false t208712 [(5,t208713),(7,t208714)])
theorem t203102_ok : checkTreeNode 12 85 15 [1,6,12,9,5,0,4,0,2,8,3] [] [] t203102 = true := by
  dsimp only [t203102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208712_ok,t208713_ok,t208714_ok]
  decide +kernel
def t203101 : CertTree := (.conflictDup 1 4 7 11)
theorem t203101_ok : checkTreeNode 12 85 15 [1,6,9,12,5,0,4,14,2,8,3] [] [] t203101 = true := by
  decide +kernel
def t203100 : CertTree := (.advance 1 3 t208711)
theorem t203100_ok : checkTreeNode 12 85 15 [1,6,9,12,5,14,4,0,2,8,3] [] [] t203100 = true := by
  dsimp only [t203100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208711_ok]
  decide +kernel
def t203099 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203099_ok : checkTreeNode 12 85 15 [1,6,9,12,5,0,4,0,2,8,3] [14] [] t203099 = true := by
  decide +kernel
def t203098 : CertTree := (.branch false t208708 [(2,t208709),(7,t208710)])
theorem t203098_ok : checkTreeNode 12 85 15 [1,7,0,5,13,6,4,0,2,9,3] [] [] t203098 = true := by
  dsimp only [t203098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208708_ok,t208709_ok,t208710_ok]
  decide +kernel
def t203097 : CertTree := (.branch false t208705 [(4,t208706),(7,t208707)])
theorem t203097_ok : checkTreeNode 12 85 15 [1,7,13,5,0,6,4,0,2,9,3] [] [] t203097 = true := by
  dsimp only [t203097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208705_ok,t208706_ok,t208707_ok]
  decide +kernel
def t203096 : CertTree := (.branch false t208702 [(2,t208703),(7,t208704)])
theorem t203096_ok : checkTreeNode 12 85 15 [1,6,0,5,9,12,4,0,2,8,3] [] [] t203096 = true := by
  dsimp only [t203096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208702_ok,t208703_ok,t208704_ok]
  decide +kernel
def t190105 : CertTree := (.advance 3 5 t203103)
theorem t190105_ok : checkTreeNode 12 85 14 [1,6,0,9,5,12,4,0,2,8,3] [] [] t190105 = true := by
  dsimp only [t190105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203103_ok]
  decide +kernel
def t190104 : CertTree := (.advance 3 5 t203102)
theorem t190104_ok : checkTreeNode 12 85 14 [1,6,12,9,5,0,4,0,2,8,3] [] [] t190104 = true := by
  dsimp only [t190104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203102_ok]
  decide +kernel
def t190103 : CertTree := (.branch false t203099 [(5,t203100),(7,t203101)])
theorem t190103_ok : checkTreeNode 12 85 14 [1,6,9,12,5,0,4,0,2,8,3] [] [] t190103 = true := by
  dsimp only [t190103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203099_ok,t203100_ok,t203101_ok]
  decide +kernel
def t190102 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190102_ok : checkTreeNode 12 85 14 [1,7,0,5,0,6,4,13,2,9,3] [] [] t190102 = true := by
  decide +kernel
def t190101 : CertTree := (.advance 8 11 t203098)
theorem t190101_ok : checkTreeNode 12 85 14 [1,7,0,5,13,6,4,0,2,9,3] [] [] t190101 = true := by
  dsimp only [t190101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203098_ok]
  decide +kernel
def t190100 : CertTree := (.advance 8 11 t203097)
theorem t190100_ok : checkTreeNode 12 85 14 [1,7,13,5,0,6,4,0,2,9,3] [] [] t190100 = true := by
  dsimp only [t190100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203097_ok]
  decide +kernel
def t190099 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190099_ok : checkTreeNode 12 85 14 [1,7,0,5,0,6,4,0,2,9,3] [13] [] t190099 = true := by
  decide +kernel
def t190098 : CertTree := (.advance 3 5 t203096)
theorem t190098_ok : checkTreeNode 12 85 14 [1,6,0,5,9,12,4,0,2,8,3] [] [] t190098 = true := by
  dsimp only [t190098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203096_ok]
  decide +kernel
def t164138 : CertTree := (.conflictDup 3 5 7 9)
theorem t164138_ok : checkTreeNode 12 85 13 [1,6,0,9,5,0,4,12,2,8,3] [] [] t164138 = true := by
  decide +kernel
def t164137 : CertTree := (.advance 8 11 t190105)
theorem t164137_ok : checkTreeNode 12 85 13 [1,6,0,9,5,12,4,0,2,8,3] [] [] t164137 = true := by
  dsimp only [t164137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190105_ok]
  decide +kernel
def t164136 : CertTree := (.advance 8 11 t190104)
theorem t164136_ok : checkTreeNode 12 85 13 [1,6,12,9,5,0,4,0,2,8,3] [] [] t164136 = true := by
  dsimp only [t164136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190104_ok]
  decide +kernel
def t164135 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164135_ok : checkTreeNode 12 85 13 [1,6,0,9,5,0,4,0,2,8,3] [12] [] t164135 = true := by
  decide +kernel
def t164134 : CertTree := (.conflictDup 0 3 6 8)
theorem t164134_ok : checkTreeNode 12 85 13 [1,6,9,0,5,0,4,12,2,8,3] [] [] t164134 = true := by
  decide +kernel
def t164133 : CertTree := (.conflictDup 0 3 5 7)
theorem t164133_ok : checkTreeNode 12 85 13 [1,6,9,0,5,12,4,0,2,8,3] [] [] t164133 = true := by
  decide +kernel
def t164132 : CertTree := (.advance 8 11 t190103)
theorem t164132_ok : checkTreeNode 12 85 13 [1,6,9,12,5,0,4,0,2,8,3] [] [] t164132 = true := by
  dsimp only [t164132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190103_ok]
  decide +kernel
def t164131 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t164131_ok : checkTreeNode 12 85 13 [1,6,9,0,5,0,4,0,2,8,3] [12] [] t164131 = true := by
  decide +kernel
def t164130 : CertTree := (.branch false t190099 [(2,t190100),(4,t190101),(7,t190102)])
theorem t164130_ok : checkTreeNode 12 85 13 [1,7,0,5,0,6,4,0,2,9,3] [] [] t164130 = true := by
  dsimp only [t164130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190099_ok,t190100_ok,t190101_ok,t190102_ok]
  decide +kernel
def t164129 : CertTree := (.conflictDup 3 5 7 9)
theorem t164129_ok : checkTreeNode 12 85 13 [1,6,0,5,9,0,4,12,2,8,3] [] [] t164129 = true := by
  decide +kernel
def t164128 : CertTree := (.advance 8 11 t190098)
theorem t164128_ok : checkTreeNode 12 85 13 [1,6,0,5,9,12,4,0,2,8,3] [] [] t164128 = true := by
  dsimp only [t164128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190098_ok]
  decide +kernel
def t164127 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t164127_ok : checkTreeNode 12 85 13 [1,6,12,5,9,0,4,0,2,8,3] [] [] t164127 = true := by
  decide +kernel
def t164126 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164126_ok : checkTreeNode 12 85 13 [1,6,0,5,9,0,4,0,2,8,3] [12] [] t164126 = true := by
  decide +kernel
def t126704 : CertTree := (.branch false t164135 [(2,t164136),(5,t164137),(7,t164138)])
theorem t126704_ok : checkTreeNode 12 85 12 [1,6,0,9,5,0,4,0,2,8,3] [] [] t126704 = true := by
  dsimp only [t126704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164135_ok,t164136_ok,t164137_ok,t164138_ok]
  decide +kernel
def t126703 : CertTree := (.branch false t164131 [(3,t164132),(5,t164133),(7,t164134)])
theorem t126703_ok : checkTreeNode 12 85 12 [1,6,9,0,5,0,4,0,2,8,3] [] [] t126703 = true := by
  dsimp only [t126703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164131_ok,t164132_ok,t164133_ok,t164134_ok]
  decide +kernel
def t126702 : CertTree := (.advance 9 11 t164130)
theorem t126702_ok : checkTreeNode 12 85 12 [1,7,0,5,0,6,4,0,2,9,3] [] [] t126702 = true := by
  dsimp only [t126702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164130_ok]
  decide +kernel
def t126701 : CertTree := (.branch false t164126 [(2,t164127),(5,t164128),(7,t164129)])
theorem t126701_ok : checkTreeNode 12 85 12 [1,6,0,5,9,0,4,0,2,8,3] [] [] t126701 = true := by
  dsimp only [t126701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164126_ok,t164127_ok,t164128_ok,t164129_ok]
  decide +kernel
def t89920 : CertTree := (.advance 9 11 t126704)
theorem t89920_ok : checkTreeNode 12 85 11 [1,6,0,9,5,0,4,0,2,8,3] [] [] t89920 = true := by
  dsimp only [t89920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126704_ok]
  decide +kernel
def t89919 : CertTree := (.advance 9 11 t126703)
theorem t89919_ok : checkTreeNode 12 85 11 [1,6,9,0,5,0,4,0,2,8,3] [] [] t89919 = true := by
  dsimp only [t89919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126703_ok]
  decide +kernel
def t89918 : CertTree := (.conflictDup 7 9 9 11)
theorem t89918_ok : checkTreeNode 12 85 11 [1,6,0,8,5,0,4,10,2,9,3] [] [] t89918 = true := by
  decide +kernel
def t89917 : CertTree := (.conflictDup 5 7 8 11)
theorem t89917_ok : checkTreeNode 12 85 11 [1,6,0,8,5,10,4,0,2,9,3] [] [] t89917 = true := by
  decide +kernel
def t89916 : CertTree := (.dual 10001 [(1429,p 0x1525071e398a),(714,p 0x1325071e398a),(714,p 0x398c)] [])
theorem t89916_ok : checkTreeNode 12 85 11 [1,6,10,8,5,0,4,0,2,9,3] [] [] t89916 = true := by
  decide +kernel
def t89915 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89915_ok : checkTreeNode 12 85 11 [1,6,0,8,5,0,4,0,2,9,3] [10] [] t89915 = true := by
  decide +kernel
def t89914 : CertTree := (.advance 8 10 t126702)
theorem t89914_ok : checkTreeNode 12 85 11 [1,7,0,5,0,6,4,0,2,9,3] [] [] t89914 = true := by
  dsimp only [t89914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126702_ok]
  decide +kernel
def t89913 : CertTree := (.advance 9 11 t126701)
theorem t89913_ok : checkTreeNode 12 85 11 [1,6,0,5,9,0,4,0,2,8,3] [] [] t89913 = true := by
  dsimp only [t89913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126701_ok]
  decide +kernel
def t89912 : CertTree := (.conflictDup 5 7 8 10)
theorem t89912_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,4,0,2,10,3] [] [] t89912 = true := by
  decide +kernel
def t89911 : CertTree := (.conflictDup 5 7 7 9)
theorem t89911_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,4,10,2,0,3] [] [] t89911 = true := by
  decide +kernel
def t89910 : CertTree := (.conflictDup 1 4 4 7)
theorem t89910_ok : checkTreeNode 12 85 11 [1,6,10,5,9,8,4,0,2,0,3] [] [] t89910 = true := by
  decide +kernel
def t89909 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89909_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,4,0,2,0,3] [10] [] t89909 = true := by
  decide +kernel
def t89908 : CertTree := (.conflictDup 7 9 9 11)
theorem t89908_ok : checkTreeNode 12 85 11 [1,6,0,5,8,0,4,10,2,9,3] [] [] t89908 = true := by
  decide +kernel
def t89907 : CertTree := (.conflictDup 5 7 8 11)
theorem t89907_ok : checkTreeNode 12 85 11 [1,6,0,5,8,10,4,0,2,9,3] [] [] t89907 = true := by
  decide +kernel
def t89906 : CertTree := (.dual 10001 [(1429,p 0x1525071e398a),(714,p 0x1325071e398a),(714,p 0x398c)] [])
theorem t89906_ok : checkTreeNode 12 85 11 [1,6,10,5,8,0,4,0,2,9,3] [] [] t89906 = true := by
  decide +kernel
def t89905 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89905_ok : checkTreeNode 12 85 11 [1,6,0,5,8,0,4,0,2,9,3] [10] [] t89905 = true := by
  decide +kernel
def t54236 : CertTree := (.conflictDup 3 5 8 10)
theorem t54236_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,4,0,2,9,3] [] [] t54236 = true := by
  decide +kernel
def t54235 : CertTree := (.conflictDup 3 5 7 9)
theorem t54235_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,4,9,2,0,3] [] [] t54235 = true := by
  decide +kernel
def t54234 : CertTree := (.dual 50 [(3,p 0xb96a4972d071683094144a083c718838c2),(1,p 0xb96a48942018c6),(4,p 0x5cb52418c6)] [])
theorem t54234_ok : checkTreeNode 12 85 10 [1,7,0,6,5,9,4,0,2,0,3] [] [] t54234 = true := by
  decide +kernel
def t54233 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t54233_ok : checkTreeNode 12 85 10 [1,7,9,6,5,0,4,0,2,0,3] [] [] t54233 = true := by
  decide +kernel
def t54232 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54232_ok : checkTreeNode 12 85 10 [1,7,0,6,5,0,4,0,2,0,3] [9] [] t54232 = true := by
  decide +kernel
def t54231 : CertTree := (.conflictDup 7 9 9 11)
theorem t54231_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,4,9,2,8,3] [] [] t54231 = true := by
  decide +kernel
def t54230 : CertTree := (.conflictDup 5 7 8 11)
theorem t54230_ok : checkTreeNode 12 85 10 [1,6,0,0,5,9,4,0,2,8,3] [] [] t54230 = true := by
  decide +kernel
def t54229 : CertTree := (.advance 8 10 t89920)
theorem t54229_ok : checkTreeNode 12 85 10 [1,6,0,9,5,0,4,0,2,8,3] [] [] t54229 = true := by
  dsimp only [t54229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89920_ok]
  decide +kernel
def t54228 : CertTree := (.advance 8 10 t89919)
theorem t54228_ok : checkTreeNode 12 85 10 [1,6,9,0,5,0,4,0,2,8,3] [] [] t54228 = true := by
  dsimp only [t54228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89919_ok]
  decide +kernel
def t54227 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54227_ok : checkTreeNode 12 85 10 [1,6,0,0,5,0,4,0,2,8,3] [9] [] t54227 = true := by
  decide +kernel
def t54226 : CertTree := (.conflictDup 5 7 9 11)
theorem t54226_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,4,0,2,9,3] [] [] t54226 = true := by
  decide +kernel
def t54225 : CertTree := (.conflictDup 4 6 6 8)
theorem t54225_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,4,9,2,0,3] [] [] t54225 = true := by
  decide +kernel
def t54224 : CertTree := (.dual 50 [(3,p 0xb96a4972d071683094144a083c718838c2),(1,p 0xb96a48942018c6),(4,p 0x5cb52418c6)] [])
theorem t54224_ok : checkTreeNode 12 85 10 [1,6,0,9,5,8,4,0,2,0,3] [] [] t54224 = true := by
  decide +kernel
def t54223 : CertTree := (.dual 10006 [(556,p 0xb96a4972d0714830941478e41862083102),(277,p 0x2e5a924c841c2908),(695,p 0xb96a4894202908),(278,p 0xb96a4894202108)] [])
theorem t54223_ok : checkTreeNode 12 85 10 [1,6,9,0,5,8,4,0,2,0,3] [] [] t54223 = true := by
  decide +kernel
def t54222 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t54222_ok : checkTreeNode 12 85 10 [1,6,0,0,5,8,4,0,2,0,3] [9] [] t54222 = true := by
  decide +kernel
def t54221 : CertTree := (.branch false t89915 [(2,t89916),(5,t89917),(7,t89918)])
theorem t54221_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,4,0,2,9,3] [] [] t54221 = true := by
  dsimp only [t54221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89915_ok,t89916_ok,t89917_ok,t89918_ok]
  decide +kernel
def t54220 : CertTree := (.conflictDup 3 5 6 8)
theorem t54220_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,4,9,2,0,3] [] [] t54220 = true := by
  decide +kernel
def t54219 : CertTree := (.conflictDup 3 5 5 7)
theorem t54219_ok : checkTreeNode 12 85 10 [1,6,0,8,5,9,4,0,2,0,3] [] [] t54219 = true := by
  decide +kernel
def t54218 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t54218_ok : checkTreeNode 12 85 10 [1,6,9,8,5,0,4,0,2,0,3] [] [] t54218 = true := by
  decide +kernel
def t54217 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54217_ok : checkTreeNode 12 85 10 [1,6,0,8,5,0,4,0,2,0,3] [9] [] t54217 = true := by
  decide +kernel
def t54216 : CertTree := (.conflictDup 1 3 8 11)
theorem t54216_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,4,0,2,9,3] [] [] t54216 = true := by
  decide +kernel
def t54215 : CertTree := (.conflictDup 0 3 6 9)
theorem t54215_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,4,9,2,0,3] [] [] t54215 = true := by
  decide +kernel
def t54214 : CertTree := (.conflictDup 1 3 4 6)
theorem t54214_ok : checkTreeNode 12 85 10 [1,6,8,0,5,9,4,0,2,0,3] [] [] t54214 = true := by
  decide +kernel
def t54213 : CertTree := (.conflictDup 1 3 3 5)
theorem t54213_ok : checkTreeNode 12 85 10 [1,6,8,9,5,0,4,0,2,0,3] [] [] t54213 = true := by
  decide +kernel
def t54212 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t54212_ok : checkTreeNode 12 85 10 [1,6,8,0,5,0,4,0,2,0,3] [9] [] t54212 = true := by
  decide +kernel
def t54211 : CertTree := (.advance 5 7 t89914)
theorem t54211_ok : checkTreeNode 12 85 10 [1,7,0,5,0,6,4,0,2,9,3] [] [] t54211 = true := by
  dsimp only [t54211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89914_ok]
  decide +kernel
def t54210 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t54210_ok : checkTreeNode 12 85 10 [1,7,0,5,0,6,4,9,2,0,3] [] [] t54210 = true := by
  decide +kernel
def t54209 : CertTree := (.dual 50 [(3,p 0xb96a4972d071683094144a083c718838c2),(1,p 0xb96a48942018c6),(4,p 0x5cb52418c6)] [])
theorem t54209_ok : checkTreeNode 12 85 10 [1,7,0,5,9,6,4,0,2,0,3] [] [] t54209 = true := by
  decide +kernel
def t54208 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t54208_ok : checkTreeNode 12 85 10 [1,7,9,5,0,6,4,0,2,0,3] [] [] t54208 = true := by
  decide +kernel
def t54207 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54207_ok : checkTreeNode 12 85 10 [1,7,0,5,0,6,4,0,2,0,3] [9] [] t54207 = true := by
  decide +kernel
def t54206 : CertTree := (.conflictDup 3 5 8 10)
theorem t54206_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,4,0,2,9,3] [] [] t54206 = true := by
  decide +kernel
def t54205 : CertTree := (.conflictDup 3 5 7 9)
theorem t54205_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,4,9,2,0,3] [] [] t54205 = true := by
  decide +kernel
def t54204 : CertTree := (.dual 50 [(3,p 0xb96a4972d071683094144a083c718838c2),(1,p 0xb96a48942018c6),(4,p 0x5cb52418c6)] [])
theorem t54204_ok : checkTreeNode 12 85 10 [1,7,0,5,6,9,4,0,2,0,3] [] [] t54204 = true := by
  decide +kernel
def t54203 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t54203_ok : checkTreeNode 12 85 10 [1,7,9,5,6,0,4,0,2,0,3] [] [] t54203 = true := by
  decide +kernel
def t54202 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54202_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,4,0,2,0,3] [9] [] t54202 = true := by
  decide +kernel
def t54201 : CertTree := (.conflictDup 7 9 9 11)
theorem t54201_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,4,9,2,8,3] [] [] t54201 = true := by
  decide +kernel
def t54200 : CertTree := (.conflictDup 5 7 8 11)
theorem t54200_ok : checkTreeNode 12 85 10 [1,6,0,5,0,9,4,0,2,8,3] [] [] t54200 = true := by
  decide +kernel
def t54199 : CertTree := (.advance 8 10 t89913)
theorem t54199_ok : checkTreeNode 12 85 10 [1,6,0,5,9,0,4,0,2,8,3] [] [] t54199 = true := by
  dsimp only [t54199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89913_ok]
  decide +kernel
def t54198 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t54198_ok : checkTreeNode 12 85 10 [1,6,9,5,0,0,4,0,2,8,3] [] [] t54198 = true := by
  decide +kernel
def t54197 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54197_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,4,0,2,8,3] [9] [] t54197 = true := by
  decide +kernel
def t54196 : CertTree := (.conflictDup 5 7 9 11)
theorem t54196_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,4,0,2,9,3] [] [] t54196 = true := by
  decide +kernel
def t54195 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t54195_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,4,9,2,0,3] [] [] t54195 = true := by
  decide +kernel
def t54194 : CertTree := (.branch false t89909 [(2,t89910),(7,t89911),(9,t89912)])
theorem t54194_ok : checkTreeNode 12 85 10 [1,6,0,5,9,8,4,0,2,0,3] [] [] t54194 = true := by
  dsimp only [t54194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89909_ok,t89910_ok,t89911_ok,t89912_ok]
  decide +kernel
def t54193 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t54193_ok : checkTreeNode 12 85 10 [1,6,9,5,0,8,4,0,2,0,3] [] [] t54193 = true := by
  decide +kernel
def t54192 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54192_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,4,0,2,0,3] [9] [] t54192 = true := by
  decide +kernel
def t54191 : CertTree := (.branch false t89905 [(2,t89906),(5,t89907),(7,t89908)])
theorem t54191_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,4,0,2,9,3] [] [] t54191 = true := by
  dsimp only [t54191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89905_ok,t89906_ok,t89907_ok,t89908_ok]
  decide +kernel
def t54190 : CertTree := (.conflictDup 3 5 6 8)
theorem t54190_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,4,9,2,0,3] [] [] t54190 = true := by
  decide +kernel
def t54189 : CertTree := (.conflictDup 3 5 5 7)
theorem t54189_ok : checkTreeNode 12 85 10 [1,6,0,5,8,9,4,0,2,0,3] [] [] t54189 = true := by
  decide +kernel
def t54188 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t54188_ok : checkTreeNode 12 85 10 [1,6,9,5,8,0,4,0,2,0,3] [] [] t54188 = true := by
  decide +kernel
def t54187 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54187_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,4,0,2,0,3] [9] [] t54187 = true := by
  decide +kernel
def t28892 : CertTree := (.branch false t54232 [(2,t54233),(5,t54234),(7,t54235),(9,t54236)])
theorem t28892_ok : checkTreeNode 12 85 9 [1,7,0,6,5,0,4,0,2,0,3] [] [] t28892 = true := by
  dsimp only [t28892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54232_ok,t54233_ok,t54234_ok,t54235_ok,t54236_ok]
  decide +kernel
def t28891 : CertTree := (.branch false t54227 [(2,t54228),(3,t54229),(5,t54230),(7,t54231)])
theorem t28891_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,4,0,2,8,3] [] [] t28891 = true := by
  dsimp only [t28891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54227_ok,t54228_ok,t54229_ok,t54230_ok,t54231_ok]
  decide +kernel
def t28890 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28890_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,4,8,2,0,3] [] [] t28890 = true := by
  decide +kernel
def t28889 : CertTree := (.branch false t54222 [(2,t54223),(3,t54224),(7,t54225),(9,t54226)])
theorem t28889_ok : checkTreeNode 12 85 9 [1,6,0,0,5,8,4,0,2,0,3] [] [] t28889 = true := by
  dsimp only [t28889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54222_ok,t54223_ok,t54224_ok,t54225_ok,t54226_ok]
  decide +kernel
def t28888 : CertTree := (.branch false t54217 [(2,t54218),(5,t54219),(7,t54220),(9,t54221)])
theorem t28888_ok : checkTreeNode 12 85 9 [1,6,0,8,5,0,4,0,2,0,3] [] [] t28888 = true := by
  dsimp only [t28888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54217_ok,t54218_ok,t54219_ok,t54220_ok,t54221_ok]
  decide +kernel
def t28887 : CertTree := (.branch false t54212 [(3,t54213),(5,t54214),(7,t54215),(9,t54216)])
theorem t28887_ok : checkTreeNode 12 85 9 [1,6,8,0,5,0,4,0,2,0,3] [] [] t28887 = true := by
  dsimp only [t28887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54212_ok,t54213_ok,t54214_ok,t54215_ok,t54216_ok]
  decide +kernel
def t28886 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28886_ok : checkTreeNode 12 85 9 [1,6,0,0,5,0,4,0,2,0,3] [8] [] t28886 = true := by
  decide +kernel
def t28885 : CertTree := (.branch false t54207 [(2,t54208),(4,t54209),(7,t54210),(9,t54211)])
theorem t28885_ok : checkTreeNode 12 85 9 [1,7,0,5,0,6,4,0,2,0,3] [] [] t28885 = true := by
  dsimp only [t28885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54207_ok,t54208_ok,t54209_ok,t54210_ok,t54211_ok]
  decide +kernel
def t28884 : CertTree := (.branch false t54202 [(2,t54203),(5,t54204),(7,t54205),(9,t54206)])
theorem t28884_ok : checkTreeNode 12 85 9 [1,7,0,5,6,0,4,0,2,0,3] [] [] t28884 = true := by
  dsimp only [t28884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54202_ok,t54203_ok,t54204_ok,t54205_ok,t54206_ok]
  decide +kernel
def t28883 : CertTree := (.branch false t54197 [(2,t54198),(4,t54199),(5,t54200),(7,t54201)])
theorem t28883_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,4,0,2,8,3] [] [] t28883 = true := by
  dsimp only [t28883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54197_ok,t54198_ok,t54199_ok,t54200_ok,t54201_ok]
  decide +kernel
def t28882 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28882_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,4,8,2,0,3] [] [] t28882 = true := by
  decide +kernel
def t28881 : CertTree := (.branch false t54192 [(2,t54193),(4,t54194),(7,t54195),(9,t54196)])
theorem t28881_ok : checkTreeNode 12 85 9 [1,6,0,5,0,8,4,0,2,0,3] [] [] t28881 = true := by
  dsimp only [t28881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54192_ok,t54193_ok,t54194_ok,t54195_ok,t54196_ok]
  decide +kernel
def t28880 : CertTree := (.branch false t54187 [(2,t54188),(5,t54189),(7,t54190),(9,t54191)])
theorem t28880_ok : checkTreeNode 12 85 9 [1,6,0,5,8,0,4,0,2,0,3] [] [] t28880 = true := by
  dsimp only [t28880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54187_ok,t54188_ok,t54189_ok,t54190_ok,t54191_ok]
  decide +kernel
def t28879 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28879_ok : checkTreeNode 12 85 9 [1,6,8,5,0,0,4,0,2,0,3] [] [] t28879 = true := by
  decide +kernel
def t28878 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28878_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,4,0,2,0,3] [8] [] t28878 = true := by
  decide +kernel
def t14632 : CertTree := (.conflictDup 7 9 9 11)
theorem t14632_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,4,7,2,6,3] [] [] t14632 = true := by
  decide +kernel
def t14631 : CertTree := (.conflictDup 5 7 8 11)
theorem t14631_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,4,0,2,6,3] [] [] t14631 = true := by
  decide +kernel
def t14630 : CertTree := (.dual 10000 [(278,p 0x5cb41c88e62873106962882),(833,p 0x5cb41c88e62873105922082),(556,p 0x731838a1082),(833,p 0x631838a1082)] [])
theorem t14630_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,4,0,2,6,3] [] [] t14630 = true := by
  decide +kernel
def t14629 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14629_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,4,0,2,6,3] [] [] t14629 = true := by
  decide +kernel
def t14628 : CertTree := (.conflictDup 0 2 8 10)
theorem t14628_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,4,0,2,6,3] [] [] t14628 = true := by
  decide +kernel
def t14627 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14627_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,4,0,2,6,3] [7] [] t14627 = true := by
  decide +kernel
def t14626 : CertTree := (.dual 10000 [(278,p 0x5cb41c88e62873106962882),(833,p 0x5cb41c88e62873105922082),(556,p 0x731838a1082),(833,p 0x631838a1082)] [])
theorem t14626_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,4,0,2,7,3] [] [] t14626 = true := by
  decide +kernel
def t14625 : CertTree := (.conflictDup 3 5 6 8)
theorem t14625_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,4,7,2,0,3] [] [] t14625 = true := by
  decide +kernel
def t14624 : CertTree := (.conflictDup 3 5 5 7)
theorem t14624_ok : checkTreeNode 12 85 8 [1,0,0,6,5,7,4,0,2,0,3] [] [] t14624 = true := by
  decide +kernel
def t14623 : CertTree := (.dual 10003 [(93,p 0x172d492e5a0e4c9314398818c3162882),(561,p 0x172d492e5a0e4c8314398818c3162882),(94,p 0xb96a4972d0726418a1cc4162882),(327,p 0x172d4912840f1cc50e1882),(514,p 0x172d4912840d18c50e1882),(93,p 0xb96a48d18c50a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t14623_ok : checkTreeNode 12 85 8 [1,0,7,6,5,0,4,0,2,0,3] [] [] t14623 = true := by
  decide +kernel
def t14622 : CertTree := (.advance 0 2 t28892)
theorem t14622_ok : checkTreeNode 12 85 8 [1,7,0,6,5,0,4,0,2,0,3] [] [] t14622 = true := by
  dsimp only [t14622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28892_ok]
  decide +kernel
def t14621 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t14621_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,4,0,2,0,3] [7] [] t14621 = true := by
  decide +kernel
def t14620 : CertTree := (.branch false t28886 [(2,t28887),(3,t28888),(5,t28889),(7,t28890),(9,t28891)])
theorem t14620_ok : checkTreeNode 12 85 8 [1,6,0,0,5,0,4,0,2,0,3] [] [] t14620 = true := by
  dsimp only [t14620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28886_ok,t28887_ok,t28888_ok,t28889_ok,t28890_ok,t28891_ok]
  decide +kernel
def t14619 : CertTree := (.conflictDup 5 7 9 11)
theorem t14619_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,4,0,2,7,3] [] [] t14619 = true := by
  decide +kernel
def t14618 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t14618_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,4,7,2,0,3] [] [] t14618 = true := by
  decide +kernel
def t14617 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t14617_ok : checkTreeNode 12 85 8 [1,0,0,5,7,6,4,0,2,0,3] [] [] t14617 = true := by
  decide +kernel
def t14616 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14616_ok : checkTreeNode 12 85 8 [1,0,7,5,0,6,4,0,2,0,3] [] [] t14616 = true := by
  decide +kernel
def t14615 : CertTree := (.advance 0 2 t28885)
theorem t14615_ok : checkTreeNode 12 85 8 [1,7,0,5,0,6,4,0,2,0,3] [] [] t14615 = true := by
  dsimp only [t14615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28885_ok]
  decide +kernel
def t14614 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t14614_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,4,0,2,0,3] [7] [] t14614 = true := by
  decide +kernel
def t14613 : CertTree := (.dual 10000 [(278,p 0x5cb41c88e62873106962882),(833,p 0x5cb41c88e62873105922082),(556,p 0x731838a1082),(833,p 0x631838a1082)] [])
theorem t14613_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,4,0,2,7,3] [] [] t14613 = true := by
  decide +kernel
def t14612 : CertTree := (.conflictDup 3 5 6 8)
theorem t14612_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,4,7,2,0,3] [] [] t14612 = true := by
  decide +kernel
def t14611 : CertTree := (.conflictDup 3 5 5 7)
theorem t14611_ok : checkTreeNode 12 85 8 [1,0,0,5,6,7,4,0,2,0,3] [] [] t14611 = true := by
  decide +kernel
def t14610 : CertTree := (.dual 10002 [(213,p 0xb96a4972d0726398a1cc4162882),(425,p 0xb96a4972d0722398a1cc4162882),(213,p 0xb96a4972d0722398a1cc4162082),(426,p 0xb96a493250722398a1cc4122082),(425,p 0x5a941cc60a1082)] [])
theorem t14610_ok : checkTreeNode 12 85 8 [1,0,7,5,6,0,4,0,2,0,3] [] [] t14610 = true := by
  decide +kernel
def t14609 : CertTree := (.advance 0 2 t28884)
theorem t14609_ok : checkTreeNode 12 85 8 [1,7,0,5,6,0,4,0,2,0,3] [] [] t14609 = true := by
  dsimp only [t14609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28884_ok]
  decide +kernel
def t14608 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t14608_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,4,0,2,0,3] [7] [] t14608 = true := by
  decide +kernel
def t14607 : CertTree := (.branch false t28878 [(2,t28879),(4,t28880),(5,t28881),(7,t28882),(9,t28883)])
theorem t14607_ok : checkTreeNode 12 85 8 [1,6,0,5,0,0,4,0,2,0,3] [] [] t14607 = true := by
  dsimp only [t14607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28878_ok,t28879_ok,t28880_ok,t28881_ok,t28882_ok,t28883_ok]
  decide +kernel
def t6822 : CertTree := (.branch false t14627 [(1,t14628),(2,t14629),(3,t14630),(5,t14631),(7,t14632)])
theorem t6822_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,4,0,2,6,3] [] [] t6822 = true := by
  dsimp only [t6822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14627_ok,t14628_ok,t14629_ok,t14630_ok,t14631_ok,t14632_ok]
  decide +kernel
def t6821 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6821_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,4,6,2,0,3] [] [] t6821 = true := by
  decide +kernel
def t6820 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t6820_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,4,0,2,0,3] [] [] t6820 = true := by
  decide +kernel
def t6819 : CertTree := (.branch false t14621 [(1,t14622),(2,t14623),(5,t14624),(7,t14625),(9,t14626)])
theorem t6819_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,4,0,2,0,3] [] [] t6819 = true := by
  dsimp only [t6819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14621_ok,t14622_ok,t14623_ok,t14624_ok,t14625_ok,t14626_ok]
  decide +kernel
def t6818 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6818_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,4,0,2,0,3] [] [] t6818 = true := by
  decide +kernel
def t6817 : CertTree := (.advance 0 2 t14620)
theorem t6817_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,4,0,2,0,3] [] [] t6817 = true := by
  dsimp only [t6817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14620_ok]
  decide +kernel
def t6816 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6816_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,4,0,2,0,3] [6] [] t6816 = true := by
  decide +kernel
def t6815 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t6815_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,4,0,2,6,3] [] [] t6815 = true := by
  decide +kernel
def t6814 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6814_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,4,6,2,0,3] [] [] t6814 = true := by
  decide +kernel
def t6813 : CertTree := (.branch false t14614 [(1,t14615),(2,t14616),(4,t14617),(7,t14618),(9,t14619)])
theorem t6813_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,4,0,2,0,3] [] [] t6813 = true := by
  dsimp only [t6813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14614_ok,t14615_ok,t14616_ok,t14617_ok,t14618_ok,t14619_ok]
  decide +kernel
def t6812 : CertTree := (.branch false t14608 [(1,t14609),(2,t14610),(5,t14611),(7,t14612),(9,t14613)])
theorem t6812_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,4,0,2,0,3] [] [] t6812 = true := by
  dsimp only [t6812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14608_ok,t14609_ok,t14610_ok,t14611_ok,t14612_ok,t14613_ok]
  decide +kernel
def t6811 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6811_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,4,0,2,0,3] [] [] t6811 = true := by
  decide +kernel
def t6810 : CertTree := (.advance 0 2 t14607)
theorem t6810_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,4,0,2,0,3] [] [] t6810 = true := by
  dsimp only [t6810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14607_ok]
  decide +kernel
def t6809 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6809_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,4,0,2,0,3] [6] [] t6809 = true := by
  decide +kernel
def t2559 : CertTree := (.branch false t6816 [(1,t6817),(2,t6818),(3,t6819),(5,t6820),(7,t6821),(9,t6822)])
theorem t2559_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,4,0,2,0,3] [] [] t2559 = true := by
  dsimp only [t2559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6816_ok,t6817_ok,t6818_ok,t6819_ok,t6820_ok,t6821_ok,t6822_ok]
  decide +kernel
def t2558 : CertTree := (.branch false t6809 [(1,t6810),(2,t6811),(4,t6812),(5,t6813),(7,t6814),(9,t6815)])
theorem t2558_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,4,0,2,0,3] [] [] t2558 = true := by
  dsimp only [t2558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6809_ok,t6810_ok,t6811_ok,t6812_ok,t6813_ok,t6814_ok,t6815_ok]
  decide +kernel
end Pure12L85
