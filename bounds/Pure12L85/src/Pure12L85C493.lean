import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202140 : CertTree := (.conflictDup 4 6 8 10)
theorem t202140_ok : checkTreeNode 12 85 15 [1,4,6,0,2,14,8,13,7,9,3] [] [] t202140 = true := by
  decide +kernel
def t202139 : CertTree := (.conflictDup 3 5 8 10)
theorem t202139_ok : checkTreeNode 12 85 15 [1,4,6,14,2,0,8,13,7,9,3] [] [] t202139 = true := by
  decide +kernel
def t202138 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202138_ok : checkTreeNode 12 85 15 [1,4,6,0,2,0,8,13,7,9,3] [14] [] t202138 = true := by
  decide +kernel
def t202137 : CertTree := (.conflictDup 5 7 7 9)
theorem t202137_ok : checkTreeNode 12 85 15 [1,4,6,0,2,13,8,14,7,9,3] [] [] t202137 = true := by
  decide +kernel
def t202136 : CertTree := (.conflictDup 3 5 8 10)
theorem t202136_ok : checkTreeNode 12 85 15 [1,4,6,14,2,13,8,0,7,9,3] [] [] t202136 = true := by
  decide +kernel
def t202135 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t202135_ok : checkTreeNode 12 85 15 [1,4,6,0,2,13,8,0,7,9,3] [14] [] t202135 = true := by
  decide +kernel
def t202134 : CertTree := (.conflictDup 5 7 7 9)
theorem t202134_ok : checkTreeNode 12 85 15 [1,4,6,0,2,14,7,8,13,9,3] [] [] t202134 = true := by
  decide +kernel
def t202133 : CertTree := (.conflictDup 0 4 8 11)
theorem t202133_ok : checkTreeNode 12 85 15 [1,4,6,14,2,0,7,8,13,9,3] [] [] t202133 = true := by
  decide +kernel
def t202132 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202132_ok : checkTreeNode 12 85 15 [1,4,6,0,2,0,7,8,13,9,3] [14] [] t202132 = true := by
  decide +kernel
def t188049 : CertTree := (.conflictDup 4 7 7 10)
theorem t188049_ok : checkTreeNode 12 85 14 [1,4,0,6,2,13,11,10,7,9,3] [] [] t188049 = true := by
  decide +kernel
def t188048 : CertTree := (.conflictDup 2 4 8 11)
theorem t188048_ok : checkTreeNode 12 85 14 [1,4,13,6,2,0,11,10,7,9,3] [] [] t188048 = true := by
  decide +kernel
def t188047 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188047_ok : checkTreeNode 12 85 14 [1,4,0,6,2,0,11,10,7,9,3] [13] [] t188047 = true := by
  decide +kernel
def t188046 : CertTree := (.conflictDup 3 6 6 8)
theorem t188046_ok : checkTreeNode 12 85 14 [1,4,0,6,2,13,10,11,7,9,3] [] [] t188046 = true := by
  decide +kernel
def t188045 : CertTree := (.conflictDup 2 4 8 11)
theorem t188045_ok : checkTreeNode 12 85 14 [1,4,13,6,2,0,10,11,7,9,3] [] [] t188045 = true := by
  decide +kernel
def t188044 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188044_ok : checkTreeNode 12 85 14 [1,4,0,6,2,0,10,11,7,9,3] [13] [] t188044 = true := by
  decide +kernel
def t188043 : CertTree := (.conflictDup 4 7 8 11)
theorem t188043_ok : checkTreeNode 12 85 14 [1,4,6,0,2,12,9,8,7,13,3] [] [] t188043 = true := by
  decide +kernel
def t188042 : CertTree := (.conflictDup 3 5 7 9)
theorem t188042_ok : checkTreeNode 12 85 14 [1,4,6,13,2,12,9,8,7,0,3] [] [] t188042 = true := by
  decide +kernel
def t188041 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t188041_ok : checkTreeNode 12 85 14 [1,4,6,0,2,12,9,8,7,0,3] [13] [] t188041 = true := by
  decide +kernel
def t188040 : CertTree := (.branch false t202138 [(3,t202139),(5,t202140)])
theorem t188040_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,8,13,7,9,3] [] [] t188040 = true := by
  dsimp only [t188040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202138_ok,t202139_ok,t202140_ok]
  decide +kernel
def t188039 : CertTree := (.branch false t202135 [(3,t202136),(7,t202137)])
theorem t188039_ok : checkTreeNode 12 85 14 [1,4,6,0,2,13,8,0,7,9,3] [] [] t188039 = true := by
  dsimp only [t188039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202135_ok,t202136_ok,t202137_ok]
  decide +kernel
def t188038 : CertTree := (.conflictDup 2 4 8 11)
theorem t188038_ok : checkTreeNode 12 85 14 [1,4,6,13,2,0,8,0,7,9,3] [] [] t188038 = true := by
  decide +kernel
def t188037 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t188037_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,8,0,7,9,3] [13] [] t188037 = true := by
  decide +kernel
def t188036 : CertTree := (.conflictDup 4 6 9 11)
theorem t188036_ok : checkTreeNode 12 85 14 [1,4,6,0,2,13,8,9,7,12,3] [] [] t188036 = true := by
  decide +kernel
def t188035 : CertTree := (.conflictDup 3 5 9 11)
theorem t188035_ok : checkTreeNode 12 85 14 [1,4,6,13,2,0,8,9,7,12,3] [] [] t188035 = true := by
  decide +kernel
def t188034 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188034_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,8,9,7,12,3] [13] [] t188034 = true := by
  decide +kernel
def t188033 : CertTree := (.conflictDup 7 9 9 11)
theorem t188033_ok : checkTreeNode 12 85 14 [1,4,6,0,2,12,8,9,7,13,3] [] [] t188033 = true := by
  decide +kernel
def t188032 : CertTree := (.conflictDup 0 4 6 9)
theorem t188032_ok : checkTreeNode 12 85 14 [1,4,6,13,2,12,8,9,7,0,3] [] [] t188032 = true := by
  decide +kernel
def t188031 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t188031_ok : checkTreeNode 12 85 14 [1,4,6,0,2,12,8,9,7,0,3] [13] [] t188031 = true := by
  decide +kernel
def t188030 : CertTree := (.conflictDup 6 8 8 11)
theorem t188030_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,7,13,8,9,3] [] [] t188030 = true := by
  decide +kernel
def t188029 : CertTree := (.conflictDup 5 7 8 11)
theorem t188029_ok : checkTreeNode 12 85 14 [1,4,6,0,2,13,7,0,8,9,3] [] [] t188029 = true := by
  decide +kernel
def t188028 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t188028_ok : checkTreeNode 12 85 14 [1,4,6,13,2,0,7,0,8,9,3] [] [] t188028 = true := by
  decide +kernel
def t188027 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t188027_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,7,0,8,9,3] [13] [] t188027 = true := by
  decide +kernel
def t188026 : CertTree := (.conflictDup 4 6 9 11)
theorem t188026_ok : checkTreeNode 12 85 14 [1,4,6,0,2,13,7,9,8,12,3] [] [] t188026 = true := by
  decide +kernel
def t188025 : CertTree := (.conflictDup 3 5 9 11)
theorem t188025_ok : checkTreeNode 12 85 14 [1,4,6,13,2,0,7,9,8,12,3] [] [] t188025 = true := by
  decide +kernel
def t188024 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188024_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,7,9,8,12,3] [13] [] t188024 = true := by
  decide +kernel
def t188023 : CertTree := (.conflictDup 6 8 9 11)
theorem t188023_ok : checkTreeNode 12 85 14 [1,4,6,0,2,12,7,9,8,13,3] [] [] t188023 = true := by
  decide +kernel
def t188022 : CertTree := (.conflictDup 0 4 6 9)
theorem t188022_ok : checkTreeNode 12 85 14 [1,4,6,13,2,12,7,9,8,0,3] [] [] t188022 = true := by
  decide +kernel
def t188021 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t188021_ok : checkTreeNode 12 85 14 [1,4,6,0,2,12,7,9,8,0,3] [13] [] t188021 = true := by
  decide +kernel
def t188020 : CertTree := (.branch false t202132 [(3,t202133),(5,t202134)])
theorem t188020_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,7,8,13,9,3] [] [] t188020 = true := by
  dsimp only [t188020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202132_ok,t202133_ok,t202134_ok]
  decide +kernel
def t188019 : CertTree := (.conflictDup 4 6 6 8)
theorem t188019_ok : checkTreeNode 12 85 14 [1,4,6,0,2,13,7,8,0,9,3] [] [] t188019 = true := by
  decide +kernel
def t188018 : CertTree := (.conflictDup 3 5 6 8)
theorem t188018_ok : checkTreeNode 12 85 14 [1,4,6,13,2,0,7,8,0,9,3] [] [] t188018 = true := by
  decide +kernel
def t188017 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t188017_ok : checkTreeNode 12 85 14 [1,4,6,0,2,0,7,8,0,9,3] [13] [] t188017 = true := by
  decide +kernel
def t160810 : CertTree := (.branch false t188047 [(2,t188048),(5,t188049)])
theorem t160810_ok : checkTreeNode 12 85 13 [1,4,0,6,2,0,11,10,7,9,3] [] [] t160810 = true := by
  dsimp only [t160810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188047_ok,t188048_ok,t188049_ok]
  decide +kernel
def t160809 : CertTree := (.branch false t188044 [(2,t188045),(5,t188046)])
theorem t160809_ok : checkTreeNode 12 85 13 [1,4,0,6,2,0,10,11,7,9,3] [] [] t160809 = true := by
  dsimp only [t160809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188044_ok,t188045_ok,t188046_ok]
  decide +kernel
def t160808 : CertTree := (.conflictDup 7 9 9 11)
theorem t160808_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,9,8,7,12,3] [] [] t160808 = true := by
  decide +kernel
def t160807 : CertTree := (.branch false t188041 [(3,t188042),(9,t188043)])
theorem t160807_ok : checkTreeNode 12 85 13 [1,4,6,0,2,12,9,8,7,0,3] [] [] t160807 = true := by
  dsimp only [t160807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188041_ok,t188042_ok,t188043_ok]
  decide +kernel
def t160806 : CertTree := (.conflictDup 1 5 6 9)
theorem t160806_ok : checkTreeNode 12 85 13 [1,4,6,12,2,0,9,8,7,0,3] [] [] t160806 = true := by
  decide +kernel
def t160805 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t160805_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,9,8,7,0,3] [12] [] t160805 = true := by
  decide +kernel
def t160804 : CertTree := (.branch false t188037 [(3,t188038),(5,t188039),(7,t188040)])
theorem t160804_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,8,0,7,9,3] [] [] t160804 = true := by
  dsimp only [t160804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188037_ok,t188038_ok,t188039_ok,t188040_ok]
  decide +kernel
def t160803 : CertTree := (.branch false t188034 [(3,t188035),(5,t188036)])
theorem t160803_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,8,9,7,12,3] [] [] t160803 = true := by
  dsimp only [t160803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188034_ok,t188035_ok,t188036_ok]
  decide +kernel
def t160802 : CertTree := (.branch false t188031 [(3,t188032),(9,t188033)])
theorem t160802_ok : checkTreeNode 12 85 13 [1,4,6,0,2,12,8,9,7,0,3] [] [] t160802 = true := by
  dsimp only [t160802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188031_ok,t188032_ok,t188033_ok]
  decide +kernel
def t160801 : CertTree := (.conflictDup 1 5 6 9)
theorem t160801_ok : checkTreeNode 12 85 13 [1,4,6,12,2,0,8,9,7,0,3] [] [] t160801 = true := by
  decide +kernel
def t160800 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t160800_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,8,9,7,0,3] [12] [] t160800 = true := by
  decide +kernel
def t160799 : CertTree := (.branch false t188027 [(3,t188028),(5,t188029),(7,t188030)])
theorem t160799_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,7,0,8,9,3] [] [] t160799 = true := by
  dsimp only [t160799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188027_ok,t188028_ok,t188029_ok,t188030_ok]
  decide +kernel
def t160798 : CertTree := (.branch false t188024 [(3,t188025),(5,t188026)])
theorem t160798_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,7,9,8,12,3] [] [] t160798 = true := by
  dsimp only [t160798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188024_ok,t188025_ok,t188026_ok]
  decide +kernel
def t160797 : CertTree := (.branch false t188021 [(3,t188022),(9,t188023)])
theorem t160797_ok : checkTreeNode 12 85 13 [1,4,6,0,2,12,7,9,8,0,3] [] [] t160797 = true := by
  dsimp only [t160797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188021_ok,t188022_ok,t188023_ok]
  decide +kernel
def t160796 : CertTree := (.conflictDup 1 5 6 9)
theorem t160796_ok : checkTreeNode 12 85 13 [1,4,6,12,2,0,7,9,8,0,3] [] [] t160796 = true := by
  decide +kernel
def t160795 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t160795_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,7,9,8,0,3] [12] [] t160795 = true := by
  decide +kernel
def t160794 : CertTree := (.branch false t188017 [(3,t188018),(5,t188019),(8,t188020)])
theorem t160794_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,7,8,0,9,3] [] [] t160794 = true := by
  dsimp only [t160794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188017_ok,t188018_ok,t188019_ok,t188020_ok]
  decide +kernel
def t160793 : CertTree := (.conflictDup 6 8 9 11)
theorem t160793_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,7,8,9,12,3] [] [] t160793 = true := by
  decide +kernel
def t160792 : CertTree := (.dual 11 [(1,p 0x172d4916a40b51c78c41852082902)] [])
theorem t160792_ok : checkTreeNode 12 85 13 [1,4,6,0,2,12,7,8,9,0,3] [] [] t160792 = true := by
  decide +kernel
def t160791 : CertTree := (.conflictDup 1 5 6 9)
theorem t160791_ok : checkTreeNode 12 85 13 [1,4,6,12,2,0,7,8,9,0,3] [] [] t160791 = true := by
  decide +kernel
def t160790 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t160790_ok : checkTreeNode 12 85 13 [1,4,6,0,2,0,7,8,9,0,3] [12] [] t160790 = true := by
  decide +kernel
def t122483 : CertTree := (.advance 9 11 t160810)
theorem t122483_ok : checkTreeNode 12 85 12 [1,4,0,6,2,0,11,10,7,9,3] [] [] t122483 = true := by
  dsimp only [t122483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160810_ok]
  decide +kernel
def t122482 : CertTree := (.conflictDup 3 6 8 11)
theorem t122482_ok : checkTreeNode 12 85 12 [1,4,0,6,2,11,0,10,7,9,3] [] [] t122482 = true := by
  decide +kernel
def t122481 : CertTree := (.conflictDup 2 5 8 11)
theorem t122481_ok : checkTreeNode 12 85 12 [1,4,11,6,2,0,0,10,7,9,3] [] [] t122481 = true := by
  decide +kernel
def t122480 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122480_ok : checkTreeNode 12 85 12 [1,4,0,6,2,0,0,10,7,9,3] [11] [] t122480 = true := by
  decide +kernel
def t122479 : CertTree := (.advance 9 11 t160809)
theorem t122479_ok : checkTreeNode 12 85 12 [1,4,0,6,2,0,10,11,7,9,3] [] [] t122479 = true := by
  dsimp only [t122479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160809_ok]
  decide +kernel
def t122478 : CertTree := (.conflictDup 3 6 8 11)
theorem t122478_ok : checkTreeNode 12 85 12 [1,4,0,6,2,11,10,0,7,9,3] [] [] t122478 = true := by
  decide +kernel
def t122477 : CertTree := (.conflictDup 2 5 8 11)
theorem t122477_ok : checkTreeNode 12 85 12 [1,4,11,6,2,0,10,0,7,9,3] [] [] t122477 = true := by
  decide +kernel
def t122476 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122476_ok : checkTreeNode 12 85 12 [1,4,0,6,2,0,10,0,7,9,3] [11] [] t122476 = true := by
  decide +kernel
def t122475 : CertTree := (.branch false t160805 [(3,t160806),(5,t160807),(9,t160808)])
theorem t122475_ok : checkTreeNode 12 85 12 [1,4,6,0,2,0,9,8,7,0,3] [] [] t122475 = true := by
  dsimp only [t122475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160805_ok,t160806_ok,t160807_ok,t160808_ok]
  decide +kernel
def t122474 : CertTree := (.advance 9 11 t160804)
theorem t122474_ok : checkTreeNode 12 85 12 [1,4,6,0,2,0,8,0,7,9,3] [] [] t122474 = true := by
  dsimp only [t122474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160804_ok]
  decide +kernel
def t122473 : CertTree := (.branch false t160800 [(3,t160801),(5,t160802),(9,t160803)])
theorem t122473_ok : checkTreeNode 12 85 12 [1,4,6,0,2,0,8,9,7,0,3] [] [] t122473 = true := by
  dsimp only [t122473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160800_ok,t160801_ok,t160802_ok,t160803_ok]
  decide +kernel
def t122472 : CertTree := (.advance 9 11 t160799)
theorem t122472_ok : checkTreeNode 12 85 12 [1,4,6,0,2,0,7,0,8,9,3] [] [] t122472 = true := by
  dsimp only [t122472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160799_ok]
  decide +kernel
def t122471 : CertTree := (.branch false t160795 [(3,t160796),(5,t160797),(9,t160798)])
theorem t122471_ok : checkTreeNode 12 85 12 [1,4,6,0,2,0,7,9,8,0,3] [] [] t122471 = true := by
  dsimp only [t122471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160795_ok,t160796_ok,t160797_ok,t160798_ok]
  decide +kernel
def t122470 : CertTree := (.advance 9 11 t160794)
theorem t122470_ok : checkTreeNode 12 85 12 [1,4,6,0,2,0,7,8,0,9,3] [] [] t122470 = true := by
  dsimp only [t122470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160794_ok]
  decide +kernel
def t122469 : CertTree := (.branch false t160790 [(3,t160791),(5,t160792),(9,t160793)])
theorem t122469_ok : checkTreeNode 12 85 12 [1,4,6,0,2,0,7,8,9,0,3] [] [] t122469 = true := by
  dsimp only [t122469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160790_ok,t160791_ok,t160792_ok,t160793_ok]
  decide +kernel
def t85492 : CertTree := (.branch false t122480 [(2,t122481),(5,t122482),(6,t122483)])
theorem t85492_ok : checkTreeNode 12 85 11 [1,4,0,6,2,0,0,10,7,9,3] [] [] t85492 = true := by
  dsimp only [t85492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122480_ok,t122481_ok,t122482_ok,t122483_ok]
  decide +kernel
def t85491 : CertTree := (.branch false t122476 [(2,t122477),(5,t122478),(7,t122479)])
theorem t85491_ok : checkTreeNode 12 85 11 [1,4,0,6,2,0,10,0,7,9,3] [] [] t85491 = true := by
  dsimp only [t85491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122476_ok,t122477_ok,t122478_ok,t122479_ok]
  decide +kernel
def t85490 : CertTree := (.conflictDup 4 6 9 11)
theorem t85490_ok : checkTreeNode 12 85 11 [1,4,0,6,2,10,0,0,7,9,3] [] [] t85490 = true := by
  decide +kernel
def t85489 : CertTree := (.conflictDup 2 4 8 10)
theorem t85489_ok : checkTreeNode 12 85 11 [1,4,10,6,2,0,0,0,7,9,3] [] [] t85489 = true := by
  decide +kernel
def t85488 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t85488_ok : checkTreeNode 12 85 11 [1,4,0,6,2,0,0,0,7,9,3] [10] [] t85488 = true := by
  decide +kernel
def t85487 : CertTree := (.advance 0 3 t122475)
theorem t85487_ok : checkTreeNode 12 85 11 [1,4,6,0,2,0,9,8,7,0,3] [] [] t85487 = true := by
  dsimp only [t85487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122475_ok]
  decide +kernel
def t85486 : CertTree := (.advance 0 3 t122474)
theorem t85486_ok : checkTreeNode 12 85 11 [1,4,6,0,2,0,8,0,7,9,3] [] [] t85486 = true := by
  dsimp only [t85486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122474_ok]
  decide +kernel
def t85485 : CertTree := (.advance 0 3 t122473)
theorem t85485_ok : checkTreeNode 12 85 11 [1,4,6,0,2,0,8,9,7,0,3] [] [] t85485 = true := by
  dsimp only [t85485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122473_ok]
  decide +kernel
def t85484 : CertTree := (.advance 0 3 t122472)
theorem t85484_ok : checkTreeNode 12 85 11 [1,4,6,0,2,0,7,0,8,9,3] [] [] t85484 = true := by
  dsimp only [t85484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122472_ok]
  decide +kernel
def t85483 : CertTree := (.advance 0 3 t122471)
theorem t85483_ok : checkTreeNode 12 85 11 [1,4,6,0,2,0,7,9,8,0,3] [] [] t85483 = true := by
  dsimp only [t85483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122471_ok]
  decide +kernel
def t85482 : CertTree := (.advance 0 3 t122470)
theorem t85482_ok : checkTreeNode 12 85 11 [1,4,6,0,2,0,7,8,0,9,3] [] [] t85482 = true := by
  dsimp only [t85482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122470_ok]
  decide +kernel
def t85481 : CertTree := (.advance 0 3 t122469)
theorem t85481_ok : checkTreeNode 12 85 11 [1,4,6,0,2,0,7,8,9,0,3] [] [] t85481 = true := by
  dsimp only [t85481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122469_ok]
  decide +kernel
def t49558 : CertTree := (.branch false t85488 [(2,t85489),(5,t85490),(6,t85491),(7,t85492)])
theorem t49558_ok : checkTreeNode 12 85 10 [1,4,0,6,2,0,0,0,7,9,3] [] [] t49558 = true := by
  dsimp only [t49558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85488_ok,t85489_ok,t85490_ok,t85491_ok,t85492_ok]
  decide +kernel
def t49557 : CertTree := (.dual 9999 [(333,p 0x172d4916a4174c9314418834618830c2),(334,p 0x172d4916a41544831439882c518828c2),(333,p 0x172d4916a41344831439882c518828c2)] [])
theorem t49557_ok : checkTreeNode 12 85 10 [1,4,0,6,2,0,0,9,7,0,3] [] [] t49557 = true := by
  decide +kernel
def t49556 : CertTree := (.dual 10003 [(323,p 0x172d492e5a0e4c9314418834618830c2),(322,p 0x172d492e5a0e4c8314398834518828c2),(323,p 0x172d492e4a0e44731439882c518828c2)] [])
theorem t49556_ok : checkTreeNode 12 85 10 [1,4,0,6,2,0,9,0,7,0,3] [] [] t49556 = true := by
  decide +kernel
def t49555 : CertTree := (.dual 9998 [(294,p 0x172d492eb92730839439c834618830c2),(294,p 0x172d492e990730839439c834618830c2),(294,p 0x172d492e990730839439c834518828c2),(2059,p 0x2d4a2239ce)] [])
theorem t49555_ok : checkTreeNode 12 85 10 [1,4,0,6,2,9,0,0,7,0,3] [] [] t49555 = true := by
  decide +kernel
def t49554 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t49554_ok : checkTreeNode 12 85 10 [1,4,9,6,2,0,0,0,7,0,3] [] [] t49554 = true := by
  decide +kernel
def t49553 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t49553_ok : checkTreeNode 12 85 10 [1,4,0,6,2,0,0,0,7,0,3] [9] [] t49553 = true := by
  decide +kernel
def t49552 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t49552_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,0,8,7,9,3] [] [] t49552 = true := by
  decide +kernel
def t49551 : CertTree := (.advance 1 3 t85487)
theorem t49551_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,9,8,7,0,3] [] [] t49551 = true := by
  dsimp only [t49551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85487_ok]
  decide +kernel
def t49550 : CertTree := (.conflictDup 0 3 4 6)
theorem t49550_ok : checkTreeNode 12 85 10 [1,4,6,0,2,9,0,8,7,0,3] [] [] t49550 = true := by
  decide +kernel
def t49549 : CertTree := (.conflictDup 2 4 7 9)
theorem t49549_ok : checkTreeNode 12 85 10 [1,4,6,9,2,0,0,8,7,0,3] [] [] t49549 = true := by
  decide +kernel
def t49548 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t49548_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,0,8,7,0,3] [9] [] t49548 = true := by
  decide +kernel
def t49547 : CertTree := (.advance 1 3 t85486)
theorem t49547_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,8,0,7,9,3] [] [] t49547 = true := by
  dsimp only [t49547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85486_ok]
  decide +kernel
def t49546 : CertTree := (.advance 1 3 t85485)
theorem t49546_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,8,9,7,0,3] [] [] t49546 = true := by
  dsimp only [t49546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85485_ok]
  decide +kernel
def t49545 : CertTree := (.conflictDup 0 3 4 6)
theorem t49545_ok : checkTreeNode 12 85 10 [1,4,6,0,2,9,8,0,7,0,3] [] [] t49545 = true := by
  decide +kernel
def t49544 : CertTree := (.conflictDup 0 3 3 5)
theorem t49544_ok : checkTreeNode 12 85 10 [1,4,6,9,2,0,8,0,7,0,3] [] [] t49544 = true := by
  decide +kernel
def t49543 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49543_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,8,0,7,0,3] [9] [] t49543 = true := by
  decide +kernel
def t49542 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t49542_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,0,7,8,9,3] [] [] t49542 = true := by
  decide +kernel
def t49541 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e44831468a41852082902),(1,p 0x2d4a1a318a)] [])
theorem t49541_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,9,7,8,0,3] [] [] t49541 = true := by
  decide +kernel
def t49540 : CertTree := (.conflictDup 0 3 4 6)
theorem t49540_ok : checkTreeNode 12 85 10 [1,4,6,0,2,9,0,7,8,0,3] [] [] t49540 = true := by
  decide +kernel
def t49539 : CertTree := (.conflictDup 2 4 7 9)
theorem t49539_ok : checkTreeNode 12 85 10 [1,4,6,9,2,0,0,7,8,0,3] [] [] t49539 = true := by
  decide +kernel
def t49538 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t49538_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,0,7,8,0,3] [9] [] t49538 = true := by
  decide +kernel
def t49537 : CertTree := (.dual 9 [(1,p 0x5cb4a04a4e44831468a41852082902),(1,p 0x25291a318a),(1,p 0x4a52)] [])
theorem t49537_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,8,7,0,9,3] [] [] t49537 = true := by
  decide +kernel
def t49536 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e44831468a41852082902),(1,p 0x2d4a1a318a)] [])
theorem t49536_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,8,7,9,0,3] [] [] t49536 = true := by
  decide +kernel
def t49535 : CertTree := (.conflictDup 0 3 4 6)
theorem t49535_ok : checkTreeNode 12 85 10 [1,4,6,0,2,9,8,7,0,0,3] [] [] t49535 = true := by
  decide +kernel
def t49534 : CertTree := (.conflictDup 2 4 6 8)
theorem t49534_ok : checkTreeNode 12 85 10 [1,4,6,9,2,0,8,7,0,0,3] [] [] t49534 = true := by
  decide +kernel
def t49533 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t49533_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,8,7,0,0,3] [9] [] t49533 = true := by
  decide +kernel
def t49532 : CertTree := (.advance 1 3 t85484)
theorem t49532_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,7,0,8,9,3] [] [] t49532 = true := by
  dsimp only [t49532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85484_ok]
  decide +kernel
def t49531 : CertTree := (.advance 1 3 t85483)
theorem t49531_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,7,9,8,0,3] [] [] t49531 = true := by
  dsimp only [t49531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85483_ok]
  decide +kernel
def t49530 : CertTree := (.conflictDup 0 3 4 6)
theorem t49530_ok : checkTreeNode 12 85 10 [1,4,6,0,2,9,7,0,8,0,3] [] [] t49530 = true := by
  decide +kernel
def t49529 : CertTree := (.conflictDup 0 3 3 5)
theorem t49529_ok : checkTreeNode 12 85 10 [1,4,6,9,2,0,7,0,8,0,3] [] [] t49529 = true := by
  decide +kernel
def t49528 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49528_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,7,0,8,0,3] [9] [] t49528 = true := by
  decide +kernel
def t49527 : CertTree := (.advance 1 3 t85482)
theorem t49527_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,7,8,0,9,3] [] [] t49527 = true := by
  dsimp only [t49527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85482_ok]
  decide +kernel
def t49526 : CertTree := (.advance 1 3 t85481)
theorem t49526_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,7,8,9,0,3] [] [] t49526 = true := by
  dsimp only [t49526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85481_ok]
  decide +kernel
def t49525 : CertTree := (.conflictDup 0 3 4 6)
theorem t49525_ok : checkTreeNode 12 85 10 [1,4,6,0,2,9,7,8,0,0,3] [] [] t49525 = true := by
  decide +kernel
def t49524 : CertTree := (.conflictDup 2 4 6 8)
theorem t49524_ok : checkTreeNode 12 85 10 [1,4,6,9,2,0,7,8,0,0,3] [] [] t49524 = true := by
  decide +kernel
def t49523 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t49523_ok : checkTreeNode 12 85 10 [1,4,6,0,2,0,7,8,0,0,3] [9] [] t49523 = true := by
  decide +kernel
def t25616 : CertTree := (.branch false t49553 [(2,t49554),(5,t49555),(6,t49556),(7,t49557),(9,t49558)])
theorem t25616_ok : checkTreeNode 12 85 9 [1,4,0,6,2,0,0,0,7,0,3] [] [] t25616 = true := by
  dsimp only [t25616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49553_ok,t49554_ok,t49555_ok,t49556_ok,t49557_ok,t49558_ok]
  decide +kernel
def t25615 : CertTree := (.conflictDup 0 3 9 11)
theorem t25615_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,0,0,7,8,3] [] [] t25615 = true := by
  decide +kernel
def t25614 : CertTree := (.branch false t49548 [(3,t49549),(5,t49550),(6,t49551),(9,t49552)])
theorem t25614_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,0,8,7,0,3] [] [] t25614 = true := by
  dsimp only [t25614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49548_ok,t49549_ok,t49550_ok,t49551_ok,t49552_ok]
  decide +kernel
def t25613 : CertTree := (.branch false t49543 [(3,t49544),(5,t49545),(7,t49546),(9,t49547)])
theorem t25613_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,8,0,7,0,3] [] [] t25613 = true := by
  dsimp only [t25613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49543_ok,t49544_ok,t49545_ok,t49546_ok,t49547_ok]
  decide +kernel
def t25612 : CertTree := (.conflictDup 1 3 4 6)
theorem t25612_ok : checkTreeNode 12 85 9 [1,4,6,0,2,8,0,0,7,0,3] [] [] t25612 = true := by
  decide +kernel
def t25611 : CertTree := (.conflictDup 1 3 3 5)
theorem t25611_ok : checkTreeNode 12 85 9 [1,4,6,8,2,0,0,0,7,0,3] [] [] t25611 = true := by
  decide +kernel
def t25610 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25610_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,0,0,7,0,3] [8] [] t25610 = true := by
  decide +kernel
def t25609 : CertTree := (.conflictDup 0 3 9 11)
theorem t25609_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,0,7,0,8,3] [] [] t25609 = true := by
  decide +kernel
def t25608 : CertTree := (.branch false t49538 [(3,t49539),(5,t49540),(6,t49541),(9,t49542)])
theorem t25608_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,0,7,8,0,3] [] [] t25608 = true := by
  dsimp only [t25608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49538_ok,t49539_ok,t49540_ok,t49541_ok,t49542_ok]
  decide +kernel
def t25607 : CertTree := (.branch false t49533 [(3,t49534),(5,t49535),(8,t49536),(9,t49537)])
theorem t25607_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,8,7,0,0,3] [] [] t25607 = true := by
  dsimp only [t25607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49533_ok,t49534_ok,t49535_ok,t49536_ok,t49537_ok]
  decide +kernel
def t25606 : CertTree := (.conflictDup 1 3 4 6)
theorem t25606_ok : checkTreeNode 12 85 9 [1,4,6,0,2,8,0,7,0,0,3] [] [] t25606 = true := by
  decide +kernel
def t25605 : CertTree := (.conflictDup 1 3 3 5)
theorem t25605_ok : checkTreeNode 12 85 9 [1,4,6,8,2,0,0,7,0,0,3] [] [] t25605 = true := by
  decide +kernel
def t25604 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t25604_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,0,7,0,0,3] [8] [] t25604 = true := by
  decide +kernel
def t25603 : CertTree := (.conflictDup 0 3 9 11)
theorem t25603_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,7,0,0,8,3] [] [] t25603 = true := by
  decide +kernel
def t25602 : CertTree := (.branch false t49528 [(3,t49529),(5,t49530),(7,t49531),(9,t49532)])
theorem t25602_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,7,0,8,0,3] [] [] t25602 = true := by
  dsimp only [t25602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49528_ok,t49529_ok,t49530_ok,t49531_ok,t49532_ok]
  decide +kernel
def t25601 : CertTree := (.branch false t49523 [(3,t49524),(5,t49525),(8,t49526),(9,t49527)])
theorem t25601_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,7,8,0,0,3] [] [] t25601 = true := by
  dsimp only [t25601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49523_ok,t49524_ok,t49525_ok,t49526_ok,t49527_ok]
  decide +kernel
def t25600 : CertTree := (.conflictDup 1 3 4 6)
theorem t25600_ok : checkTreeNode 12 85 9 [1,4,6,0,2,8,7,0,0,0,3] [] [] t25600 = true := by
  decide +kernel
def t25599 : CertTree := (.conflictDup 1 3 3 5)
theorem t25599_ok : checkTreeNode 12 85 9 [1,4,6,8,2,0,7,0,0,0,3] [] [] t25599 = true := by
  decide +kernel
def t25598 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25598_ok : checkTreeNode 12 85 9 [1,4,6,0,2,0,7,0,0,0,3] [8] [] t25598 = true := by
  decide +kernel
def t12594 : CertTree := (.dual 10000 [(270,p 0x175d5448314398834518828c2),(271,p 0x175d344831439882c518828c2),(540,p 0x175d33c731439882c518828c2),(2162,p 0x2689e318c)] [])
theorem t12594_ok : checkTreeNode 12 85 8 [1,4,0,6,2,0,0,0,0,7,3] [] [] t12594 = true := by
  decide +kernel
def t12593 : CertTree := (.advance 3 5 t25616)
theorem t12593_ok : checkTreeNode 12 85 8 [1,4,0,6,2,0,0,0,7,0,3] [] [] t12593 = true := by
  dsimp only [t12593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25616_ok]
  decide +kernel
def t12592 : CertTree := (.dual 10003 [(526,p 0x2eb9694174c8314398834518828c2),(527,p 0x2eb96941344831439882c518828c2),(263,p 0x1725291a318a),(789,p 0x2a4a52),(1316,p 0x5294)] [])
theorem t12592_ok : checkTreeNode 12 85 8 [1,4,0,6,2,0,0,7,0,0,3] [] [] t12592 = true := by
  decide +kernel
def t12591 : CertTree := (.dual 9997 [(345,p 0x2ebae520e448314418834518828c2),(345,p 0x2ebae520e448314398834518828c2),(344,p 0x2ebae520e44831439882c518828c2),(345,p 0x5d321081a318a),(1380,p 0x2a4a52),(689,p 0x5294)] [])
theorem t12591_ok : checkTreeNode 12 85 8 [1,4,0,6,2,0,7,0,0,0,3] [] [] t12591 = true := by
  decide +kernel
def t12590 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12590_ok : checkTreeNode 12 85 8 [1,4,0,6,2,7,0,0,0,0,3] [] [] t12590 = true := by
  decide +kernel
def t12589 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t12589_ok : checkTreeNode 12 85 8 [1,4,7,6,2,0,0,0,0,0,3] [] [] t12589 = true := by
  decide +kernel
def t12588 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t12588_ok : checkTreeNode 12 85 8 [1,4,0,6,2,0,0,0,0,0,3] [7] [] t12588 = true := by
  decide +kernel
def t12587 : CertTree := (.conflictDup 1 3 9 11)
theorem t12587_ok : checkTreeNode 12 85 8 [1,4,6,0,2,0,0,0,0,7,3] [] [] t12587 = true := by
  decide +kernel
def t12586 : CertTree := (.branch false t25610 [(3,t25611),(5,t25612),(6,t25613),(7,t25614),(9,t25615)])
theorem t12586_ok : checkTreeNode 12 85 8 [1,4,6,0,2,0,0,0,7,0,3] [] [] t12586 = true := by
  dsimp only [t12586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25610_ok,t25611_ok,t25612_ok,t25613_ok,t25614_ok,t25615_ok]
  decide +kernel
def t12585 : CertTree := (.branch false t25604 [(3,t25605),(5,t25606),(6,t25607),(8,t25608),(9,t25609)])
theorem t12585_ok : checkTreeNode 12 85 8 [1,4,6,0,2,0,0,7,0,0,3] [] [] t12585 = true := by
  dsimp only [t12585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25604_ok,t25605_ok,t25606_ok,t25607_ok,t25608_ok,t25609_ok]
  decide +kernel
def t12584 : CertTree := (.branch false t25598 [(3,t25599),(5,t25600),(7,t25601),(8,t25602),(9,t25603)])
theorem t12584_ok : checkTreeNode 12 85 8 [1,4,6,0,2,0,7,0,0,0,3] [] [] t12584 = true := by
  dsimp only [t12584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25598_ok,t25599_ok,t25600_ok,t25601_ok,t25602_ok,t25603_ok]
  decide +kernel
def t12583 : CertTree := (.dual 20 [(1,p 0x2ebae992730839478c41862083102),(7,p 0x5d344739c2108),(4,p 0x9a239ce)] [])
theorem t12583_ok : checkTreeNode 12 85 8 [1,4,6,0,2,7,0,0,0,0,3] [] [] t12583 = true := by
  decide +kernel
def t12582 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t12582_ok : checkTreeNode 12 85 8 [1,4,6,7,2,0,0,0,0,0,3] [] [] t12582 = true := by
  decide +kernel
def t12581 : CertTree := (.dual 48 [(2,p 0x5d75d74c831478c41852082902),(1,p 0x5d75d344731468a41842082102),(2,p 0x5d75d144731468841842082102),(3,p 0x5d74513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t12581_ok : checkTreeNode 12 85 8 [1,4,6,0,2,0,0,0,0,0,3] [7] [] t12581 = true := by
  decide +kernel
def t5426 : CertTree := (.branch false t12588 [(2,t12589),(5,t12590),(6,t12591),(7,t12592),(8,t12593),(9,t12594)])
theorem t5426_ok : checkTreeNode 12 85 7 [1,4,0,6,2,0,0,0,0,0,3] [] [] t5426 = true := by
  dsimp only [t5426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12588_ok,t12589_ok,t12590_ok,t12591_ok,t12592_ok,t12593_ok,t12594_ok]
  decide +kernel
def t5425 : CertTree := (.branch false t12581 [(3,t12582),(5,t12583),(6,t12584),(7,t12585),(8,t12586),(9,t12587)])
theorem t5425_ok : checkTreeNode 12 85 7 [1,4,6,0,2,0,0,0,0,0,3] [] [] t5425 = true := by
  dsimp only [t5425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12581_ok,t12582_ok,t12583_ok,t12584_ok,t12585_ok,t12586_ok,t12587_ok]
  decide +kernel
end Pure12L85
