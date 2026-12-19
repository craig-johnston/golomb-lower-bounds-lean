import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198881 : CertTree := (.conflictDup 3 6 7 10)
theorem t198881_ok : checkTreeNode 12 85 14 [2,1,0,6,9,10,8,13,5,7,4] [] [] t198881 = true := by
  decide +kernel
def t198880 : CertTree := (.conflictDup 0 3 8 11)
theorem t198880_ok : checkTreeNode 12 85 14 [2,1,13,6,9,10,8,0,5,7,4] [] [] t198880 = true := by
  decide +kernel
def t198879 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198879_ok : checkTreeNode 12 85 14 [2,1,0,6,9,10,8,0,5,7,4] [13] [] t198879 = true := by
  decide +kernel
def t198878 : CertTree := (.conflictDup 5 7 7 9)
theorem t198878_ok : checkTreeNode 12 85 14 [2,1,0,6,9,8,10,13,5,7,4] [] [] t198878 = true := by
  decide +kernel
def t198877 : CertTree := (.conflictDup 0 3 8 11)
theorem t198877_ok : checkTreeNode 12 85 14 [2,1,13,6,9,8,10,0,5,7,4] [] [] t198877 = true := by
  decide +kernel
def t198876 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198876_ok : checkTreeNode 12 85 14 [2,1,0,6,9,8,10,0,5,7,4] [13] [] t198876 = true := by
  decide +kernel
def t198875 : CertTree := (.conflictDup 5 7 7 10)
theorem t198875_ok : checkTreeNode 12 85 14 [2,1,0,6,8,13,9,10,5,7,4] [] [] t198875 = true := by
  decide +kernel
def t198874 : CertTree := (.conflictDup 0 3 8 11)
theorem t198874_ok : checkTreeNode 12 85 14 [2,1,13,6,8,0,9,10,5,7,4] [] [] t198874 = true := by
  decide +kernel
def t198873 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198873_ok : checkTreeNode 12 85 14 [2,1,0,6,8,0,9,10,5,7,4] [13] [] t198873 = true := by
  decide +kernel
def t198872 : CertTree := (.conflictDup 4 6 7 9)
theorem t198872_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,9,13,5,7,4] [] [] t198872 = true := by
  decide +kernel
def t198871 : CertTree := (.conflictDup 0 3 8 11)
theorem t198871_ok : checkTreeNode 12 85 14 [2,1,13,6,8,10,9,0,5,7,4] [] [] t198871 = true := by
  decide +kernel
def t198870 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198870_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,9,0,5,7,4] [13] [] t198870 = true := by
  decide +kernel
def t198869 : CertTree := (.conflictDup 5 7 7 10)
theorem t198869_ok : checkTreeNode 12 85 14 [2,1,0,6,8,9,13,10,5,7,4] [] [] t198869 = true := by
  decide +kernel
def t198868 : CertTree := (.conflictDup 0 3 8 11)
theorem t198868_ok : checkTreeNode 12 85 14 [2,1,13,6,8,9,0,10,5,7,4] [] [] t198868 = true := by
  decide +kernel
def t198867 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198867_ok : checkTreeNode 12 85 14 [2,1,0,6,8,9,0,10,5,7,4] [13] [] t198867 = true := by
  decide +kernel
def t198866 : CertTree := (.conflictDup 3 6 6 8)
theorem t198866_ok : checkTreeNode 12 85 14 [2,1,0,6,8,9,10,13,5,7,4] [] [] t198866 = true := by
  decide +kernel
def t198865 : CertTree := (.conflictDup 0 3 8 11)
theorem t198865_ok : checkTreeNode 12 85 14 [2,1,13,6,8,9,10,0,5,7,4] [] [] t198865 = true := by
  decide +kernel
def t198864 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198864_ok : checkTreeNode 12 85 14 [2,1,0,6,8,9,10,0,5,7,4] [13] [] t198864 = true := by
  decide +kernel
def t180561 : CertTree := (.branch false t198879 [(2,t198880),(7,t198881)])
theorem t180561_ok : checkTreeNode 12 85 13 [2,1,0,6,9,10,8,0,5,7,4] [] [] t180561 = true := by
  dsimp only [t180561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198879_ok,t198880_ok,t198881_ok]
  decide +kernel
def t180560 : CertTree := (.branch false t198876 [(2,t198877),(7,t198878)])
theorem t180560_ok : checkTreeNode 12 85 13 [2,1,0,6,9,8,10,0,5,7,4] [] [] t180560 = true := by
  dsimp only [t180560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198876_ok,t198877_ok,t198878_ok]
  decide +kernel
def t180559 : CertTree := (.branch false t198873 [(2,t198874),(5,t198875)])
theorem t180559_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,9,10,5,7,4] [] [] t180559 = true := by
  dsimp only [t180559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198873_ok,t198874_ok,t198875_ok]
  decide +kernel
def t180558 : CertTree := (.branch false t198870 [(2,t198871),(7,t198872)])
theorem t180558_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,9,0,5,7,4] [] [] t180558 = true := by
  dsimp only [t180558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198870_ok,t198871_ok,t198872_ok]
  decide +kernel
def t180557 : CertTree := (.branch false t198867 [(2,t198868),(6,t198869)])
theorem t180557_ok : checkTreeNode 12 85 13 [2,1,0,6,8,9,0,10,5,7,4] [] [] t180557 = true := by
  dsimp only [t180557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198867_ok,t198868_ok,t198869_ok]
  decide +kernel
def t180556 : CertTree := (.branch false t198864 [(2,t198865),(7,t198866)])
theorem t180556_ok : checkTreeNode 12 85 13 [2,1,0,6,8,9,10,0,5,7,4] [] [] t180556 = true := by
  dsimp only [t180556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198864_ok,t198865_ok,t198866_ok]
  decide +kernel
def t149180 : CertTree := (.advance 8 10 t180561)
theorem t149180_ok : checkTreeNode 12 85 12 [2,1,0,6,9,10,8,0,5,7,4] [] [] t149180 = true := by
  dsimp only [t149180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180561_ok]
  decide +kernel
def t149179 : CertTree := (.advance 8 10 t180560)
theorem t149179_ok : checkTreeNode 12 85 12 [2,1,0,6,9,8,10,0,5,7,4] [] [] t149179 = true := by
  dsimp only [t149179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180560_ok]
  decide +kernel
def t149178 : CertTree := (.advance 8 10 t180559)
theorem t149178_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,9,10,5,7,4] [] [] t149178 = true := by
  dsimp only [t149178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180559_ok]
  decide +kernel
def t149177 : CertTree := (.advance 8 10 t180558)
theorem t149177_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,9,0,5,7,4] [] [] t149177 = true := by
  dsimp only [t149177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180558_ok]
  decide +kernel
def t149176 : CertTree := (.advance 8 10 t180557)
theorem t149176_ok : checkTreeNode 12 85 12 [2,1,0,6,8,9,0,10,5,7,4] [] [] t149176 = true := by
  dsimp only [t149176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180557_ok]
  decide +kernel
def t149175 : CertTree := (.advance 8 10 t180556)
theorem t149175_ok : checkTreeNode 12 85 12 [2,1,0,6,8,9,10,0,5,7,4] [] [] t149175 = true := by
  dsimp only [t149175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180556_ok]
  decide +kernel
def t149174 : CertTree := (.conflictDup 4 7 7 10)
theorem t149174_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,11,5,9,4] [] [] t149174 = true := by
  decide +kernel
def t149173 : CertTree := (.conflictDup 1 4 8 11)
theorem t149173_ok : checkTreeNode 12 85 12 [2,1,11,6,10,7,8,0,5,9,4] [] [] t149173 = true := by
  decide +kernel
def t149172 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t149172_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,0,5,9,4] [11] [] t149172 = true := by
  decide +kernel
def t149171 : CertTree := (.conflictDup 6 8 8 11)
theorem t149171_ok : checkTreeNode 12 85 12 [2,1,0,6,7,9,8,11,5,10,4] [] [] t149171 = true := by
  decide +kernel
def t149170 : CertTree := (.conflictDup 0 3 9 11)
theorem t149170_ok : checkTreeNode 12 85 12 [2,1,11,6,7,9,8,0,5,10,4] [] [] t149170 = true := by
  decide +kernel
def t149169 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t149169_ok : checkTreeNode 12 85 12 [2,1,0,6,7,9,8,0,5,10,4] [11] [] t149169 = true := by
  decide +kernel
def t109904 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t109904_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,8,10,5,7,4] [] [] t109904 = true := by
  decide +kernel
def t109903 : CertTree := (.conflictDup 3 5 8 11)
theorem t109903_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,8,0,5,7,4] [] [] t109903 = true := by
  decide +kernel
def t109902 : CertTree := (.conflictDup 1 3 9 11)
theorem t109902_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,8,0,5,7,4] [] [] t109902 = true := by
  decide +kernel
def t109901 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109901_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,8,0,5,7,4] [10] [] t109901 = true := by
  decide +kernel
def t109900 : CertTree := (.conflictDup 3 5 7 9)
theorem t109900_ok : checkTreeNode 12 85 11 [2,1,0,6,9,0,8,10,5,7,4] [] [] t109900 = true := by
  decide +kernel
def t109899 : CertTree := (.advance 9 11 t149180)
theorem t109899_ok : checkTreeNode 12 85 11 [2,1,0,6,9,10,8,0,5,7,4] [] [] t109899 = true := by
  dsimp only [t109899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149180_ok]
  decide +kernel
def t109898 : CertTree := (.conflictDup 1 3 9 11)
theorem t109898_ok : checkTreeNode 12 85 11 [2,1,10,6,9,0,8,0,5,7,4] [] [] t109898 = true := by
  decide +kernel
def t109897 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109897_ok : checkTreeNode 12 85 11 [2,1,0,6,9,0,8,0,5,7,4] [10] [] t109897 = true := by
  decide +kernel
def t109896 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t109896_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,10,9,5,7,4] [] [] t109896 = true := by
  decide +kernel
def t109895 : CertTree := (.conflictDup 3 5 8 11)
theorem t109895_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,0,9,5,7,4] [] [] t109895 = true := by
  decide +kernel
def t109894 : CertTree := (.conflictDup 1 3 9 11)
theorem t109894_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,0,9,5,7,4] [] [] t109894 = true := by
  decide +kernel
def t109893 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109893_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,9,5,7,4] [10] [] t109893 = true := by
  decide +kernel
def t109892 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t109892_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,9,10,5,7,4] [] [] t109892 = true := by
  decide +kernel
def t109891 : CertTree := (.conflictDup 3 5 8 11)
theorem t109891_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,9,0,5,7,4] [] [] t109891 = true := by
  decide +kernel
def t109890 : CertTree := (.conflictDup 1 3 9 11)
theorem t109890_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,9,0,5,7,4] [] [] t109890 = true := by
  decide +kernel
def t109889 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109889_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,9,0,5,7,4] [10] [] t109889 = true := by
  decide +kernel
def t109888 : CertTree := (.conflictDup 3 5 7 9)
theorem t109888_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,10,5,7,4] [] [] t109888 = true := by
  decide +kernel
def t109887 : CertTree := (.advance 9 11 t149179)
theorem t109887_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,10,0,5,7,4] [] [] t109887 = true := by
  dsimp only [t109887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149179_ok]
  decide +kernel
def t109886 : CertTree := (.conflictDup 1 3 9 11)
theorem t109886_ok : checkTreeNode 12 85 11 [2,1,10,6,9,8,0,0,5,7,4] [] [] t109886 = true := by
  decide +kernel
def t109885 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109885_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,0,5,7,4] [10] [] t109885 = true := by
  decide +kernel
def t109884 : CertTree := (.advance 9 11 t149178)
theorem t109884_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,9,10,5,7,4] [] [] t109884 = true := by
  dsimp only [t109884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149178_ok]
  decide +kernel
def t109883 : CertTree := (.advance 9 11 t149177)
theorem t109883_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,9,0,5,7,4] [] [] t109883 = true := by
  dsimp only [t109883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149177_ok]
  decide +kernel
def t109882 : CertTree := (.conflictDup 1 3 9 11)
theorem t109882_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,9,0,5,7,4] [] [] t109882 = true := by
  decide +kernel
def t109881 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109881_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,9,0,5,7,4] [10] [] t109881 = true := by
  decide +kernel
def t109880 : CertTree := (.advance 9 11 t149176)
theorem t109880_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,10,5,7,4] [] [] t109880 = true := by
  dsimp only [t109880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149176_ok]
  decide +kernel
def t109879 : CertTree := (.advance 9 11 t149175)
theorem t109879_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,10,0,5,7,4] [] [] t109879 = true := by
  dsimp only [t109879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149175_ok]
  decide +kernel
def t109878 : CertTree := (.conflictDup 1 3 9 11)
theorem t109878_ok : checkTreeNode 12 85 11 [2,1,10,6,8,9,0,0,5,7,4] [] [] t109878 = true := by
  decide +kernel
def t109877 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109877_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,0,5,7,4] [10] [] t109877 = true := by
  decide +kernel
def t109876 : CertTree := (.conflictDup 3 5 9 11)
theorem t109876_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,7,5,10,4] [] [] t109876 = true := by
  decide +kernel
def t109875 : CertTree := (.conflictDup 4 6 6 8)
theorem t109875_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,10,7,5,0,4] [] [] t109875 = true := by
  decide +kernel
def t109874 : CertTree := (.conflictDup 1 4 4 6)
theorem t109874_ok : checkTreeNode 12 85 11 [2,1,10,6,8,9,0,7,5,0,4] [] [] t109874 = true := by
  decide +kernel
def t109873 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109873_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,0,7,5,0,4] [10] [] t109873 = true := by
  decide +kernel
def t109872 : CertTree := (.conflictDup 6 8 8 11)
theorem t109872_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,7,10,5,8,4] [] [] t109872 = true := by
  decide +kernel
def t109871 : CertTree := (.conflictDup 3 5 5 7)
theorem t109871_ok : checkTreeNode 12 85 11 [2,1,0,6,10,9,7,0,5,8,4] [] [] t109871 = true := by
  decide +kernel
def t109870 : CertTree := (.conflictDup 1 4 8 11)
theorem t109870_ok : checkTreeNode 12 85 11 [2,1,10,6,0,9,7,0,5,8,4] [] [] t109870 = true := by
  decide +kernel
def t109869 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109869_ok : checkTreeNode 12 85 11 [2,1,0,6,0,9,7,0,5,8,4] [10] [] t109869 = true := by
  decide +kernel
def t109868 : CertTree := (.conflictDup 6 8 8 11)
theorem t109868_ok : checkTreeNode 12 85 11 [2,1,0,6,9,0,7,10,5,8,4] [] [] t109868 = true := by
  decide +kernel
def t109867 : CertTree := (.conflictDup 5 7 8 11)
theorem t109867_ok : checkTreeNode 12 85 11 [2,1,0,6,9,10,7,0,5,8,4] [] [] t109867 = true := by
  decide +kernel
def t109866 : CertTree := (.conflictDup 1 4 8 11)
theorem t109866_ok : checkTreeNode 12 85 11 [2,1,10,6,9,0,7,0,5,8,4] [] [] t109866 = true := by
  decide +kernel
def t109865 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t109865_ok : checkTreeNode 12 85 11 [2,1,0,6,9,0,7,0,5,8,4] [10] [] t109865 = true := by
  decide +kernel
def t109864 : CertTree := (.conflictDup 5 7 7 9)
theorem t109864_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,10,5,9,4] [] [] t109864 = true := by
  decide +kernel
def t109863 : CertTree := (.conflictDup 4 6 8 11)
theorem t109863_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,7,0,5,9,4] [] [] t109863 = true := by
  decide +kernel
def t109862 : CertTree := (.conflictDup 0 3 9 11)
theorem t109862_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,7,0,5,9,4] [] [] t109862 = true := by
  decide +kernel
def t109861 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109861_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,0,5,9,4] [10] [] t109861 = true := by
  decide +kernel
def t109860 : CertTree := (.conflictDup 3 5 9 11)
theorem t109860_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,7,0,5,10,4] [] [] t109860 = true := by
  decide +kernel
def t109859 : CertTree := (.conflictDup 4 6 6 8)
theorem t109859_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,7,10,5,0,4] [] [] t109859 = true := by
  decide +kernel
def t109858 : CertTree := (.conflictDup 2 4 5 7)
theorem t109858_ok : checkTreeNode 12 85 11 [2,1,10,6,8,9,7,0,5,0,4] [] [] t109858 = true := by
  decide +kernel
def t109857 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109857_ok : checkTreeNode 12 85 11 [2,1,0,6,8,9,7,0,5,0,4] [10] [] t109857 = true := by
  decide +kernel
def t109856 : CertTree := (.conflictDup 5 7 8 11)
theorem t109856_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,10,9,5,8,4] [] [] t109856 = true := by
  decide +kernel
def t109855 : CertTree := (.conflictDup 4 6 8 11)
theorem t109855_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,0,9,5,8,4] [] [] t109855 = true := by
  decide +kernel
def t109854 : CertTree := (.conflictDup 1 4 8 11)
theorem t109854_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,0,9,5,8,4] [] [] t109854 = true := by
  decide +kernel
def t109853 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109853_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,9,5,8,4] [10] [] t109853 = true := by
  decide +kernel
def t109852 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109852_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,9,10,5,8,4] [] [] t109852 = true := by
  decide +kernel
def t109851 : CertTree := (.conflictDup 4 6 8 11)
theorem t109851_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,9,0,5,8,4] [] [] t109851 = true := by
  decide +kernel
def t109850 : CertTree := (.conflictDup 1 4 8 11)
theorem t109850_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,9,0,5,8,4] [] [] t109850 = true := by
  decide +kernel
def t109849 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109849_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,9,0,5,8,4] [10] [] t109849 = true := by
  decide +kernel
def t109848 : CertTree := (.conflictDup 3 5 7 9)
theorem t109848_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,10,5,8,4] [] [] t109848 = true := by
  decide +kernel
def t109847 : CertTree := (.conflictDup 5 7 8 11)
theorem t109847_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,10,0,5,8,4] [] [] t109847 = true := by
  decide +kernel
def t109846 : CertTree := (.conflictDup 1 4 8 11)
theorem t109846_ok : checkTreeNode 12 85 11 [2,1,10,6,9,7,0,0,5,8,4] [] [] t109846 = true := by
  decide +kernel
def t109845 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109845_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,0,5,8,4] [10] [] t109845 = true := by
  decide +kernel
def t109844 : CertTree := (.conflictDup 3 5 8 10)
theorem t109844_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,8,5,10,4] [] [] t109844 = true := by
  decide +kernel
def t109843 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t109843_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,10,8,5,0,4] [] [] t109843 = true := by
  decide +kernel
def t109842 : CertTree := (.conflictDup 0 3 7 9)
theorem t109842_ok : checkTreeNode 12 85 11 [2,1,10,6,9,7,0,8,5,0,4] [] [] t109842 = true := by
  decide +kernel
def t109841 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109841_ok : checkTreeNode 12 85 11 [2,1,0,6,9,7,0,8,5,0,4] [10] [] t109841 = true := by
  decide +kernel
def t109840 : CertTree := (.conflictDup 6 8 8 11)
theorem t109840_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,10,5,9,4] [] [] t109840 = true := by
  decide +kernel
def t109839 : CertTree := (.branch false t149172 [(2,t149173),(7,t149174)])
theorem t109839_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,8,0,5,9,4] [] [] t109839 = true := by
  dsimp only [t109839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149172_ok,t149173_ok,t149174_ok]
  decide +kernel
def t109838 : CertTree := (.conflictDup 0 3 9 11)
theorem t109838_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,8,0,5,9,4] [] [] t109838 = true := by
  decide +kernel
def t109837 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109837_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,0,5,9,4] [10] [] t109837 = true := by
  decide +kernel
def t109836 : CertTree := (.conflictDup 3 5 9 11)
theorem t109836_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,9,0,5,10,4] [] [] t109836 = true := by
  decide +kernel
def t109835 : CertTree := (.conflictDup 4 6 7 9)
theorem t109835_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,9,10,5,0,4] [] [] t109835 = true := by
  decide +kernel
def t109834 : CertTree := (.conflictDup 2 4 5 7)
theorem t109834_ok : checkTreeNode 12 85 11 [2,1,10,6,8,7,9,0,5,0,4] [] [] t109834 = true := by
  decide +kernel
def t109833 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109833_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,9,0,5,0,4] [10] [] t109833 = true := by
  decide +kernel
def t109832 : CertTree := (.branch false t149169 [(2,t149170),(7,t149171)])
theorem t109832_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,8,0,5,10,4] [] [] t109832 = true := by
  dsimp only [t109832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149169_ok,t149170_ok,t149171_ok]
  decide +kernel
def t109831 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t109831_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,8,10,5,0,4] [] [] t109831 = true := by
  decide +kernel
def t109830 : CertTree := (.conflictDup 1 4 5 7)
theorem t109830_ok : checkTreeNode 12 85 11 [2,1,10,6,7,9,8,0,5,0,4] [] [] t109830 = true := by
  decide +kernel
def t109829 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109829_ok : checkTreeNode 12 85 11 [2,1,0,6,7,9,8,0,5,0,4] [10] [] t109829 = true := by
  decide +kernel
def t109828 : CertTree := (.conflictDup 7 9 9 11)
theorem t109828_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,9,5,10,4] [] [] t109828 = true := by
  decide +kernel
def t109827 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t109827_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,10,9,5,0,4] [] [] t109827 = true := by
  decide +kernel
def t109826 : CertTree := (.conflictDup 0 3 3 5)
theorem t109826_ok : checkTreeNode 12 85 11 [2,1,10,6,7,8,0,9,5,0,4] [] [] t109826 = true := by
  decide +kernel
def t109825 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109825_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,9,5,0,4] [10] [] t109825 = true := by
  decide +kernel
def t109824 : CertTree := (.conflictDup 4 6 8 10)
theorem t109824_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,9,0,5,10,4] [] [] t109824 = true := by
  decide +kernel
def t109823 : CertTree := (.conflictDup 4 6 7 9)
theorem t109823_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,9,10,5,0,4] [] [] t109823 = true := by
  decide +kernel
def t109822 : CertTree := (.conflictDup 1 4 5 7)
theorem t109822_ok : checkTreeNode 12 85 11 [2,1,10,6,7,8,9,0,5,0,4] [] [] t109822 = true := by
  decide +kernel
def t109821 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109821_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,9,0,5,0,4] [10] [] t109821 = true := by
  decide +kernel
def t72169 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t72169_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,9,5,7,4] [] [] t72169 = true := by
  decide +kernel
def t72168 : CertTree := (.branch false t109901 [(2,t109902),(4,t109903),(7,t109904)])
theorem t72168_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,8,0,5,7,4] [] [] t72168 = true := by
  dsimp only [t72168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109901_ok,t109902_ok,t109903_ok,t109904_ok]
  decide +kernel
def t72167 : CertTree := (.branch false t109897 [(2,t109898),(5,t109899),(7,t109900)])
theorem t72167_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,8,0,5,7,4] [] [] t72167 = true := by
  dsimp only [t72167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109897_ok,t109898_ok,t109899_ok,t109900_ok]
  decide +kernel
def t72166 : CertTree := (.conflictDup 1 4 8 11)
theorem t72166_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,8,0,5,7,4] [] [] t72166 = true := by
  decide +kernel
def t72165 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72165_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,0,5,7,4] [9] [] t72165 = true := by
  decide +kernel
def t72164 : CertTree := (.branch false t109893 [(2,t109894),(4,t109895),(6,t109896)])
theorem t72164_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,9,5,7,4] [] [] t72164 = true := by
  dsimp only [t72164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109893_ok,t109894_ok,t109895_ok,t109896_ok]
  decide +kernel
def t72163 : CertTree := (.branch false t109889 [(2,t109890),(4,t109891),(7,t109892)])
theorem t72163_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,9,0,5,7,4] [] [] t72163 = true := by
  dsimp only [t72163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109889_ok,t109890_ok,t109891_ok,t109892_ok]
  decide +kernel
def t72162 : CertTree := (.branch false t109885 [(2,t109886),(6,t109887),(7,t109888)])
theorem t72162_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,0,0,5,7,4] [] [] t72162 = true := by
  dsimp only [t72162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109885_ok,t109886_ok,t109887_ok,t109888_ok]
  decide +kernel
def t72161 : CertTree := (.conflictDup 1 4 8 11)
theorem t72161_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,0,0,5,7,4] [] [] t72161 = true := by
  decide +kernel
def t72160 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72160_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,0,5,7,4] [9] [] t72160 = true := by
  decide +kernel
def t72159 : CertTree := (.conflictDup 3 5 7 9)
theorem t72159_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,9,5,7,4] [] [] t72159 = true := by
  decide +kernel
def t72158 : CertTree := (.branch false t109881 [(2,t109882),(5,t109883),(7,t109884)])
theorem t72158_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,9,0,5,7,4] [] [] t72158 = true := by
  dsimp only [t72158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109881_ok,t109882_ok,t109883_ok,t109884_ok]
  decide +kernel
def t72157 : CertTree := (.branch false t109877 [(2,t109878),(6,t109879),(7,t109880)])
theorem t72157_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,0,0,5,7,4] [] [] t72157 = true := by
  dsimp only [t72157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109877_ok,t109878_ok,t109879_ok,t109880_ok]
  decide +kernel
def t72156 : CertTree := (.conflictDup 1 4 8 11)
theorem t72156_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,0,0,5,7,4] [] [] t72156 = true := by
  decide +kernel
def t72155 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t72155_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,0,5,7,4] [9] [] t72155 = true := by
  decide +kernel
def t72154 : CertTree := (.conflictDup 3 5 8 10)
theorem t72154_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,7,5,9,4] [] [] t72154 = true := by
  decide +kernel
def t72153 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t72153_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,9,7,5,0,4] [] [] t72153 = true := by
  decide +kernel
def t72152 : CertTree := (.branch false t109873 [(2,t109874),(6,t109875),(9,t109876)])
theorem t72152_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,0,7,5,0,4] [] [] t72152 = true := by
  dsimp only [t72152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109873_ok,t109874_ok,t109875_ok,t109876_ok]
  decide +kernel
def t72151 : CertTree := (.conflictDup 0 3 7 9)
theorem t72151_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,0,7,5,0,4] [] [] t72151 = true := by
  decide +kernel
def t72150 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t72150_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,7,5,0,4] [9] [] t72150 = true := by
  decide +kernel
def t72149 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t72149_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,9,5,8,4] [] [] t72149 = true := by
  decide +kernel
def t72148 : CertTree := (.branch false t109869 [(2,t109870),(4,t109871),(7,t109872)])
theorem t72148_ok : checkTreeNode 12 85 10 [2,1,0,6,0,9,7,0,5,8,4] [] [] t72148 = true := by
  dsimp only [t72148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109869_ok,t109870_ok,t109871_ok,t109872_ok]
  decide +kernel
def t72147 : CertTree := (.branch false t109865 [(2,t109866),(5,t109867),(7,t109868)])
theorem t72147_ok : checkTreeNode 12 85 10 [2,1,0,6,9,0,7,0,5,8,4] [] [] t72147 = true := by
  dsimp only [t72147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109865_ok,t109866_ok,t109867_ok,t109868_ok]
  decide +kernel
def t72146 : CertTree := (.conflictDup 0 3 9 11)
theorem t72146_ok : checkTreeNode 12 85 10 [2,1,9,6,0,0,7,0,5,8,4] [] [] t72146 = true := by
  decide +kernel
def t72145 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72145_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,0,5,8,4] [9] [] t72145 = true := by
  decide +kernel
def t72144 : CertTree := (.branch false t109861 [(2,t109862),(4,t109863),(7,t109864)])
theorem t72144_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,0,5,9,4] [] [] t72144 = true := by
  dsimp only [t72144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109861_ok,t109862_ok,t109863_ok,t109864_ok]
  decide +kernel
def t72143 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t72143_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,9,5,0,4] [] [] t72143 = true := by
  decide +kernel
def t72142 : CertTree := (.conflictDup 3 5 5 7)
theorem t72142_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,7,0,5,0,4] [] [] t72142 = true := by
  decide +kernel
def t72141 : CertTree := (.conflictDup 2 4 5 7)
theorem t72141_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,7,0,5,0,4] [] [] t72141 = true := by
  decide +kernel
def t72140 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72140_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,0,5,0,4] [9] [] t72140 = true := by
  decide +kernel
def t72139 : CertTree := (.conflictDup 3 5 8 10)
theorem t72139_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,7,0,5,9,4] [] [] t72139 = true := by
  decide +kernel
def t72138 : CertTree := (.conflictDup 3 5 7 9)
theorem t72138_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,7,9,5,0,4] [] [] t72138 = true := by
  decide +kernel
def t72137 : CertTree := (.branch false t109857 [(2,t109858),(7,t109859),(9,t109860)])
theorem t72137_ok : checkTreeNode 12 85 10 [2,1,0,6,8,9,7,0,5,0,4] [] [] t72137 = true := by
  dsimp only [t72137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109857_ok,t109858_ok,t109859_ok,t109860_ok]
  decide +kernel
def t72136 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72136_ok : checkTreeNode 12 85 10 [2,1,9,6,8,0,7,0,5,0,4] [] [] t72136 = true := by
  decide +kernel
def t72135 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72135_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,7,0,5,0,4] [9] [] t72135 = true := by
  decide +kernel
def t72134 : CertTree := (.branch false t109853 [(2,t109854),(4,t109855),(6,t109856)])
theorem t72134_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,9,5,8,4] [] [] t72134 = true := by
  dsimp only [t72134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109853_ok,t109854_ok,t109855_ok,t109856_ok]
  decide +kernel
def t72133 : CertTree := (.branch false t109849 [(2,t109850),(4,t109851),(7,t109852)])
theorem t72133_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,9,0,5,8,4] [] [] t72133 = true := by
  dsimp only [t72133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109849_ok,t109850_ok,t109851_ok,t109852_ok]
  decide +kernel
def t72132 : CertTree := (.branch false t109845 [(2,t109846),(6,t109847),(7,t109848)])
theorem t72132_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,0,0,5,8,4] [] [] t72132 = true := by
  dsimp only [t72132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109845_ok,t109846_ok,t109847_ok,t109848_ok]
  decide +kernel
def t72131 : CertTree := (.conflictDup 0 3 9 11)
theorem t72131_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,0,0,5,8,4] [] [] t72131 = true := by
  decide +kernel
def t72130 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72130_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,0,5,8,4] [9] [] t72130 = true := by
  decide +kernel
def t72129 : CertTree := (.conflictDup 7 9 9 11)
theorem t72129_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,8,5,9,4] [] [] t72129 = true := by
  decide +kernel
def t72128 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t72128_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,9,8,5,0,4] [] [] t72128 = true := by
  decide +kernel
def t72127 : CertTree := (.branch false t109841 [(2,t109842),(6,t109843),(9,t109844)])
theorem t72127_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,0,8,5,0,4] [] [] t72127 = true := by
  dsimp only [t72127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109841_ok,t109842_ok,t109843_ok,t109844_ok]
  decide +kernel
def t72126 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t72126_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,0,8,5,0,4] [] [] t72126 = true := by
  decide +kernel
def t72125 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t72125_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,8,5,0,4] [9] [] t72125 = true := by
  decide +kernel
def t72124 : CertTree := (.branch false t109837 [(2,t109838),(4,t109839),(7,t109840)])
theorem t72124_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,0,5,9,4] [] [] t72124 = true := by
  dsimp only [t72124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109837_ok,t109838_ok,t109839_ok,t109840_ok]
  decide +kernel
def t72123 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t72123_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,9,5,0,4] [] [] t72123 = true := by
  decide +kernel
def t72122 : CertTree := (.conflictDup 3 5 5 7)
theorem t72122_ok : checkTreeNode 12 85 10 [2,1,0,6,9,7,8,0,5,0,4] [] [] t72122 = true := by
  decide +kernel
def t72121 : CertTree := (.conflictDup 2 4 5 7)
theorem t72121_ok : checkTreeNode 12 85 10 [2,1,9,6,0,7,8,0,5,0,4] [] [] t72121 = true := by
  decide +kernel
def t72120 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72120_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,0,5,0,4] [9] [] t72120 = true := by
  decide +kernel
def t72119 : CertTree := (.conflictDup 3 5 8 10)
theorem t72119_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,0,5,9,4] [] [] t72119 = true := by
  decide +kernel
def t72118 : CertTree := (.conflictDup 3 5 7 9)
theorem t72118_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,9,5,0,4] [] [] t72118 = true := by
  decide +kernel
def t72117 : CertTree := (.branch false t109833 [(2,t109834),(7,t109835),(9,t109836)])
theorem t72117_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,9,0,5,0,4] [] [] t72117 = true := by
  dsimp only [t72117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109833_ok,t109834_ok,t109835_ok,t109836_ok]
  decide +kernel
def t72116 : CertTree := (.conflictDup 2 4 4 6)
theorem t72116_ok : checkTreeNode 12 85 10 [2,1,9,6,8,7,0,0,5,0,4] [] [] t72116 = true := by
  decide +kernel
def t72115 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72115_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,0,5,0,4] [9] [] t72115 = true := by
  decide +kernel
def t72114 : CertTree := (.conflictDup 3 5 9 11)
theorem t72114_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,8,0,5,9,4] [] [] t72114 = true := by
  decide +kernel
def t72113 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t72113_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,8,9,5,0,4] [] [] t72113 = true := by
  decide +kernel
def t72112 : CertTree := (.branch false t109829 [(2,t109830),(7,t109831),(9,t109832)])
theorem t72112_ok : checkTreeNode 12 85 10 [2,1,0,6,7,9,8,0,5,0,4] [] [] t72112 = true := by
  dsimp only [t72112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109829_ok,t109830_ok,t109831_ok,t109832_ok]
  decide +kernel
def t72111 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t72111_ok : checkTreeNode 12 85 10 [2,1,9,6,7,0,8,0,5,0,4] [] [] t72111 = true := by
  decide +kernel
def t72110 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t72110_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,8,0,5,0,4] [9] [] t72110 = true := by
  decide +kernel
def t72109 : CertTree := (.conflictDup 3 5 9 11)
theorem t72109_ok : checkTreeNode 12 85 10 [2,1,0,6,7,8,0,0,5,9,4] [] [] t72109 = true := by
  decide +kernel
def t72108 : CertTree := (.branch false t109825 [(2,t109826),(6,t109827),(9,t109828)])
theorem t72108_ok : checkTreeNode 12 85 10 [2,1,0,6,7,8,0,9,5,0,4] [] [] t72108 = true := by
  dsimp only [t72108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109825_ok,t109826_ok,t109827_ok,t109828_ok]
  decide +kernel
def t72107 : CertTree := (.branch false t109821 [(2,t109822),(7,t109823),(9,t109824)])
theorem t72107_ok : checkTreeNode 12 85 10 [2,1,0,6,7,8,9,0,5,0,4] [] [] t72107 = true := by
  dsimp only [t72107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109821_ok,t109822_ok,t109823_ok,t109824_ok]
  decide +kernel
def t72106 : CertTree := (.conflictDup 2 4 4 6)
theorem t72106_ok : checkTreeNode 12 85 10 [2,1,9,6,7,8,0,0,5,0,4] [] [] t72106 = true := by
  decide +kernel
def t72105 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72105_ok : checkTreeNode 12 85 10 [2,1,0,6,7,8,0,0,5,0,4] [9] [] t72105 = true := by
  decide +kernel
def t38721 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t38721_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,8,5,7,4] [] [] t38721 = true := by
  decide +kernel
def t38720 : CertTree := (.branch false t72165 [(2,t72166),(4,t72167),(5,t72168),(7,t72169)])
theorem t38720_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,0,5,7,4] [] [] t38720 = true := by
  dsimp only [t38720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72165_ok,t72166_ok,t72167_ok,t72168_ok,t72169_ok]
  decide +kernel
def t38719 : CertTree := (.branch false t72160 [(2,t72161),(4,t72162),(6,t72163),(7,t72164)])
theorem t38719_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,0,5,7,4] [] [] t38719 = true := by
  dsimp only [t38719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72160_ok,t72161_ok,t72162_ok,t72163_ok,t72164_ok]
  decide +kernel
def t38718 : CertTree := (.branch false t72155 [(2,t72156),(5,t72157),(6,t72158),(7,t72159)])
theorem t38718_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,0,5,7,4] [] [] t38718 = true := by
  dsimp only [t38718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72155_ok,t72156_ok,t72157_ok,t72158_ok,t72159_ok]
  decide +kernel
def t38717 : CertTree := (.conflictDup 0 3 9 11)
theorem t38717_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,0,5,7,4] [] [] t38717 = true := by
  decide +kernel
def t38716 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t38716_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,0,5,7,4] [8] [] t38716 = true := by
  decide +kernel
def t38715 : CertTree := (.conflictDup 7 9 9 11)
theorem t38715_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,7,5,8,4] [] [] t38715 = true := by
  decide +kernel
def t38714 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38714_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,7,5,0,4] [] [] t38714 = true := by
  decide +kernel
def t38713 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t38713_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,7,5,0,4] [] [] t38713 = true := by
  decide +kernel
def t38712 : CertTree := (.branch false t72150 [(2,t72151),(5,t72152),(6,t72153),(9,t72154)])
theorem t38712_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,7,5,0,4] [] [] t38712 = true := by
  dsimp only [t38712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72150_ok,t72151_ok,t72152_ok,t72153_ok,t72154_ok]
  decide +kernel
def t38711 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t38711_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,7,5,0,4] [] [] t38711 = true := by
  decide +kernel
def t38710 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t38710_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,7,5,0,4] [8] [] t38710 = true := by
  decide +kernel
def t38709 : CertTree := (.branch false t72145 [(2,t72146),(4,t72147),(5,t72148),(7,t72149)])
theorem t38709_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,5,8,4] [] [] t38709 = true := by
  dsimp only [t38709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72145_ok,t72146_ok,t72147_ok,t72148_ok,t72149_ok]
  decide +kernel
def t38708 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38708_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,8,5,0,4] [] [] t38708 = true := by
  decide +kernel
def t38707 : CertTree := (.branch false t72140 [(2,t72141),(4,t72142),(7,t72143),(9,t72144)])
theorem t38707_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,7,0,5,0,4] [] [] t38707 = true := by
  dsimp only [t38707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72140_ok,t72141_ok,t72142_ok,t72143_ok,t72144_ok]
  decide +kernel
def t38706 : CertTree := (.branch false t72135 [(2,t72136),(5,t72137),(7,t72138),(9,t72139)])
theorem t38706_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,7,0,5,0,4] [] [] t38706 = true := by
  dsimp only [t38706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72135_ok,t72136_ok,t72137_ok,t72138_ok,t72139_ok]
  decide +kernel
def t38705 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t38705_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,7,0,5,0,4] [] [] t38705 = true := by
  decide +kernel
def t38704 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t38704_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,5,0,4] [8] [] t38704 = true := by
  decide +kernel
def t38703 : CertTree := (.branch false t72130 [(2,t72131),(4,t72132),(6,t72133),(7,t72134)])
theorem t38703_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,5,8,4] [] [] t38703 = true := by
  dsimp only [t38703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72130_ok,t72131_ok,t72132_ok,t72133_ok,t72134_ok]
  decide +kernel
def t38702 : CertTree := (.branch false t72125 [(2,t72126),(4,t72127),(6,t72128),(9,t72129)])
theorem t38702_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,8,5,0,4] [] [] t38702 = true := by
  dsimp only [t38702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72125_ok,t72126_ok,t72127_ok,t72128_ok,t72129_ok]
  decide +kernel
def t38701 : CertTree := (.branch false t72120 [(2,t72121),(4,t72122),(7,t72123),(9,t72124)])
theorem t38701_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,8,0,5,0,4] [] [] t38701 = true := by
  dsimp only [t38701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72120_ok,t72121_ok,t72122_ok,t72123_ok,t72124_ok]
  decide +kernel
def t38700 : CertTree := (.branch false t72115 [(2,t72116),(6,t72117),(7,t72118),(9,t72119)])
theorem t38700_ok : checkTreeNode 12 85 9 [2,1,0,6,8,7,0,0,5,0,4] [] [] t38700 = true := by
  dsimp only [t38700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72115_ok,t72116_ok,t72117_ok,t72118_ok,t72119_ok]
  decide +kernel
def t38699 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t38699_ok : checkTreeNode 12 85 9 [2,1,8,6,0,7,0,0,5,0,4] [] [] t38699 = true := by
  decide +kernel
def t38698 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t38698_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,5,0,4] [8] [] t38698 = true := by
  decide +kernel
def t38697 : CertTree := (.conflictDup 3 5 8 10)
theorem t38697_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,5,8,4] [] [] t38697 = true := by
  decide +kernel
def t38696 : CertTree := (.conflictDup 3 5 7 9)
theorem t38696_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,8,5,0,4] [] [] t38696 = true := by
  decide +kernel
def t38695 : CertTree := (.branch false t72110 [(2,t72111),(5,t72112),(7,t72113),(9,t72114)])
theorem t38695_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,8,0,5,0,4] [] [] t38695 = true := by
  dsimp only [t38695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72110_ok,t72111_ok,t72112_ok,t72113_ok,t72114_ok]
  decide +kernel
def t38694 : CertTree := (.branch false t72105 [(2,t72106),(6,t72107),(7,t72108),(9,t72109)])
theorem t38694_ok : checkTreeNode 12 85 9 [2,1,0,6,7,8,0,0,5,0,4] [] [] t38694 = true := by
  dsimp only [t38694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72105_ok,t72106_ok,t72107_ok,t72108_ok,t72109_ok]
  decide +kernel
def t38693 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t38693_ok : checkTreeNode 12 85 9 [2,1,8,6,7,0,0,0,5,0,4] [] [] t38693 = true := by
  decide +kernel
def t38692 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t38692_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,5,0,4] [8] [] t38692 = true := by
  decide +kernel
def t19259 : CertTree := (.branch false t38716 [(2,t38717),(4,t38718),(5,t38719),(6,t38720),(7,t38721)])
theorem t19259_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,5,7,4] [] [] t19259 = true := by
  dsimp only [t19259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38716_ok,t38717_ok,t38718_ok,t38719_ok,t38720_ok,t38721_ok]
  decide +kernel
def t19258 : CertTree := (.branch false t38710 [(2,t38711),(4,t38712),(5,t38713),(6,t38714),(9,t38715)])
theorem t19258_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,7,5,0,4] [] [] t19258 = true := by
  dsimp only [t19258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38710_ok,t38711_ok,t38712_ok,t38713_ok,t38714_ok,t38715_ok]
  decide +kernel
def t19257 : CertTree := (.branch false t38704 [(2,t38705),(4,t38706),(5,t38707),(7,t38708),(9,t38709)])
theorem t19257_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,7,0,5,0,4] [] [] t19257 = true := by
  dsimp only [t19257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38704_ok,t38705_ok,t38706_ok,t38707_ok,t38708_ok,t38709_ok]
  decide +kernel
def t19256 : CertTree := (.branch false t38698 [(2,t38699),(4,t38700),(6,t38701),(7,t38702),(9,t38703)])
theorem t19256_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,0,0,5,0,4] [] [] t19256 = true := by
  dsimp only [t19256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38698_ok,t38699_ok,t38700_ok,t38701_ok,t38702_ok,t38703_ok]
  decide +kernel
def t19255 : CertTree := (.branch false t38692 [(2,t38693),(5,t38694),(6,t38695),(7,t38696),(9,t38697)])
theorem t19255_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,0,0,5,0,4] [] [] t19255 = true := by
  dsimp only [t19255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38692_ok,t38693_ok,t38694_ok,t38695_ok,t38696_ok,t38697_ok]
  decide +kernel
def t19254 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19254_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,0,0,5,0,4] [] [] t19254 = true := by
  decide +kernel
def t19253 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19253_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,5,0,4] [7] [] t19253 = true := by
  decide +kernel
def t8886 : CertTree := (.branch false t19253 [(2,t19254),(4,t19255),(5,t19256),(6,t19257),(7,t19258),(9,t19259)])
theorem t8886_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,0,0,5,0,4] [] [] t8886 = true := by
  dsimp only [t8886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19253_ok,t19254_ok,t19255_ok,t19256_ok,t19257_ok,t19258_ok,t19259_ok]
  decide +kernel
end Pure12L85
