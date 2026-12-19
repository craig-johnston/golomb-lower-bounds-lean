import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208834 : CertTree := (.conflictDup 2 5 7 10)
theorem t208834_ok : checkTreeNode 12 85 16 [1,7,4,14,9,13,6,10,15,2,3] [] [] t208834 = true := by
  decide +kernel
def t208833 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208833_ok : checkTreeNode 12 85 16 [1,7,4,14,9,13,6,10,0,2,3] [15] [] t208833 = true := by
  decide +kernel
def t203522 : CertTree := (.conflictDup 6 8 8 10)
theorem t203522_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,6,10,14,2,3] [] [] t203522 = true := by
  decide +kernel
def t203521 : CertTree := (.conflictDup 0 4 5 8)
theorem t203521_ok : checkTreeNode 12 85 15 [1,8,4,14,7,11,6,10,0,2,3] [] [] t203521 = true := by
  decide +kernel
def t203520 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203520_ok : checkTreeNode 12 85 15 [1,8,4,0,7,11,6,10,0,2,3] [14] [] t203520 = true := by
  decide +kernel
def t203519 : CertTree := (.conflictDup 6 8 8 10)
theorem t203519_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,6,10,14,2,3] [] [] t203519 = true := by
  decide +kernel
def t203518 : CertTree := (.conflictDup 1 5 5 8)
theorem t203518_ok : checkTreeNode 12 85 15 [1,8,4,11,7,14,6,10,0,2,3] [] [] t203518 = true := by
  decide +kernel
def t203517 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203517_ok : checkTreeNode 12 85 15 [1,8,4,11,7,0,6,10,0,2,3] [14] [] t203517 = true := by
  decide +kernel
def t203516 : CertTree := (.conflictDup 4 7 7 11)
theorem t203516_ok : checkTreeNode 12 85 15 [1,0,4,7,12,9,6,14,8,2,3] [] [] t203516 = true := by
  decide +kernel
def t203515 : CertTree := (.conflictDup 0 2 5 7)
theorem t203515_ok : checkTreeNode 12 85 15 [1,14,4,7,12,9,6,0,8,2,3] [] [] t203515 = true := by
  decide +kernel
def t203514 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t203514_ok : checkTreeNode 12 85 15 [1,0,4,7,12,9,6,0,8,2,3] [14] [] t203514 = true := by
  decide +kernel
def t203513 : CertTree := (.conflictDup 5 7 8 11)
theorem t203513_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,6,10,14,2,3] [] [] t203513 = true := by
  decide +kernel
def t203512 : CertTree := (.branch false t208833 [(8,t208834)])
theorem t203512_ok : checkTreeNode 12 85 15 [1,7,4,14,9,13,6,10,0,2,3] [] [] t203512 = true := by
  dsimp only [t203512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208833_ok,t208834_ok]
  decide +kernel
def t203511 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203511_ok : checkTreeNode 12 85 15 [1,7,4,0,9,13,6,10,0,2,3] [14] [] t203511 = true := by
  decide +kernel
def t191014 : CertTree := (.conflictDup 2 5 7 11)
theorem t191014_ok : checkTreeNode 12 85 14 [1,0,4,11,10,8,6,13,7,2,3] [] [] t191014 = true := by
  decide +kernel
def t191013 : CertTree := (.conflictDup 0 2 5 7)
theorem t191013_ok : checkTreeNode 12 85 14 [1,13,4,11,10,8,6,0,7,2,3] [] [] t191013 = true := by
  decide +kernel
def t191012 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191012_ok : checkTreeNode 12 85 14 [1,0,4,11,10,8,6,0,7,2,3] [13] [] t191012 = true := by
  decide +kernel
def t191011 : CertTree := (.conflictDup 3 5 6 8)
theorem t191011_ok : checkTreeNode 12 85 14 [1,0,4,11,8,10,6,13,7,2,3] [] [] t191011 = true := by
  decide +kernel
def t191010 : CertTree := (.conflictDup 0 3 4 6)
theorem t191010_ok : checkTreeNode 12 85 14 [1,13,4,11,8,10,6,0,7,2,3] [] [] t191010 = true := by
  decide +kernel
def t191009 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191009_ok : checkTreeNode 12 85 14 [1,0,4,11,8,10,6,0,7,2,3] [13] [] t191009 = true := by
  decide +kernel
def t191008 : CertTree := (.conflictDup 4 7 7 11)
theorem t191008_ok : checkTreeNode 12 85 14 [1,0,4,10,8,11,6,13,7,2,3] [] [] t191008 = true := by
  decide +kernel
def t191007 : CertTree := (.conflictDup 1 3 5 7)
theorem t191007_ok : checkTreeNode 12 85 14 [1,13,4,10,8,11,6,0,7,2,3] [] [] t191007 = true := by
  decide +kernel
def t191006 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191006_ok : checkTreeNode 12 85 14 [1,0,4,10,8,11,6,0,7,2,3] [13] [] t191006 = true := by
  decide +kernel
def t191005 : CertTree := (.branch false t203520 [(3,t203521),(8,t203522)])
theorem t191005_ok : checkTreeNode 12 85 14 [1,8,4,0,7,11,6,10,0,2,3] [] [] t191005 = true := by
  dsimp only [t191005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203520_ok,t203521_ok,t203522_ok]
  decide +kernel
def t191004 : CertTree := (.branch false t203517 [(5,t203518),(8,t203519)])
theorem t191004_ok : checkTreeNode 12 85 14 [1,8,4,11,7,0,6,10,0,2,3] [] [] t191004 = true := by
  dsimp only [t191004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203517_ok,t203518_ok,t203519_ok]
  decide +kernel
def t191003 : CertTree := (.branch false t203514 [(1,t203515),(7,t203516)])
theorem t191003_ok : checkTreeNode 12 85 14 [1,0,4,7,12,9,6,0,8,2,3] [] [] t191003 = true := by
  dsimp only [t191003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203514_ok,t203515_ok,t203516_ok]
  decide +kernel
def t191002 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t191002_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,6,10,13,2,3] [] [] t191002 = true := by
  decide +kernel
def t191001 : CertTree := (.branch false t203511 [(3,t203512),(8,t203513)])
theorem t191001_ok : checkTreeNode 12 85 14 [1,7,4,0,9,13,6,10,0,2,3] [] [] t191001 = true := by
  dsimp only [t191001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203511_ok,t203512_ok,t203513_ok]
  decide +kernel
def t191000 : CertTree := (.dual 2 [(1,p 0xa4a4318c)] [])
theorem t191000_ok : checkTreeNode 12 85 14 [1,7,4,13,9,0,6,10,0,2,3] [] [] t191000 = true := by
  decide +kernel
def t190999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190999_ok : checkTreeNode 12 85 14 [1,7,4,0,9,0,6,10,0,2,3] [13] [] t190999 = true := by
  decide +kernel
def t166081 : CertTree := (.branch false t191012 [(1,t191013),(7,t191014)])
theorem t166081_ok : checkTreeNode 12 85 13 [1,0,4,11,10,8,6,0,7,2,3] [] [] t166081 = true := by
  dsimp only [t166081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191012_ok,t191013_ok,t191014_ok]
  decide +kernel
def t166080 : CertTree := (.branch false t191009 [(1,t191010),(7,t191011)])
theorem t166080_ok : checkTreeNode 12 85 13 [1,0,4,11,8,10,6,0,7,2,3] [] [] t166080 = true := by
  dsimp only [t166080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191009_ok,t191010_ok,t191011_ok]
  decide +kernel
def t166079 : CertTree := (.branch false t191006 [(1,t191007),(7,t191008)])
theorem t166079_ok : checkTreeNode 12 85 13 [1,0,4,10,8,11,6,0,7,2,3] [] [] t166079 = true := by
  dsimp only [t166079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191006_ok,t191007_ok,t191008_ok]
  decide +kernel
def t166078 : CertTree := (.advance 0 3 t191005)
theorem t166078_ok : checkTreeNode 12 85 13 [1,8,4,0,7,11,6,10,0,2,3] [] [] t166078 = true := by
  dsimp only [t166078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191005_ok]
  decide +kernel
def t166077 : CertTree := (.advance 0 3 t191004)
theorem t166077_ok : checkTreeNode 12 85 13 [1,8,4,11,7,0,6,10,0,2,3] [] [] t166077 = true := by
  dsimp only [t166077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191004_ok]
  decide +kernel
def t166076 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166076_ok : checkTreeNode 12 85 13 [1,0,4,7,0,9,6,12,8,2,3] [] [] t166076 = true := by
  decide +kernel
def t166075 : CertTree := (.advance 8 11 t191003)
theorem t166075_ok : checkTreeNode 12 85 13 [1,0,4,7,12,9,6,0,8,2,3] [] [] t166075 = true := by
  dsimp only [t166075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191003_ok]
  decide +kernel
def t166074 : CertTree := (.conflictDup 0 2 8 11)
theorem t166074_ok : checkTreeNode 12 85 13 [1,12,4,7,0,9,6,0,8,2,3] [] [] t166074 = true := by
  decide +kernel
def t166073 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166073_ok : checkTreeNode 12 85 13 [1,0,4,7,0,9,6,0,8,2,3] [12] [] t166073 = true := by
  decide +kernel
def t166072 : CertTree := (.branch false t190999 [(3,t191000),(5,t191001),(8,t191002)])
theorem t166072_ok : checkTreeNode 12 85 13 [1,7,4,0,9,0,6,10,0,2,3] [] [] t166072 = true := by
  dsimp only [t166072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190999_ok,t191000_ok,t191001_ok,t191002_ok]
  decide +kernel
def t130020 : CertTree := (.conflictDup 4 6 7 9)
theorem t130020_ok : checkTreeNode 12 85 12 [1,0,4,0,10,8,6,11,7,2,3] [] [] t130020 = true := by
  decide +kernel
def t130019 : CertTree := (.advance 8 11 t166081)
theorem t130019_ok : checkTreeNode 12 85 12 [1,0,4,11,10,8,6,0,7,2,3] [] [] t130019 = true := by
  dsimp only [t130019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166081_ok]
  decide +kernel
def t130018 : CertTree := (.conflictDup 0 2 8 11)
theorem t130018_ok : checkTreeNode 12 85 12 [1,11,4,0,10,8,6,0,7,2,3] [] [] t130018 = true := by
  decide +kernel
def t130017 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t130017_ok : checkTreeNode 12 85 12 [1,0,4,0,10,8,6,0,7,2,3] [11] [] t130017 = true := by
  decide +kernel
def t130016 : CertTree := (.conflictDup 4 6 7 9)
theorem t130016_ok : checkTreeNode 12 85 12 [1,0,4,0,8,10,6,11,7,2,3] [] [] t130016 = true := by
  decide +kernel
def t130015 : CertTree := (.advance 8 11 t166080)
theorem t130015_ok : checkTreeNode 12 85 12 [1,0,4,11,8,10,6,0,7,2,3] [] [] t130015 = true := by
  dsimp only [t130015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166080_ok]
  decide +kernel
def t130014 : CertTree := (.conflictDup 0 2 8 11)
theorem t130014_ok : checkTreeNode 12 85 12 [1,11,4,0,8,10,6,0,7,2,3] [] [] t130014 = true := by
  decide +kernel
def t130013 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t130013_ok : checkTreeNode 12 85 12 [1,0,4,0,8,10,6,0,7,2,3] [11] [] t130013 = true := by
  decide +kernel
def t130012 : CertTree := (.conflictDup 3 5 7 9)
theorem t130012_ok : checkTreeNode 12 85 12 [1,0,4,10,8,0,6,11,7,2,3] [] [] t130012 = true := by
  decide +kernel
def t130011 : CertTree := (.advance 8 11 t166079)
theorem t130011_ok : checkTreeNode 12 85 12 [1,0,4,10,8,11,6,0,7,2,3] [] [] t130011 = true := by
  dsimp only [t130011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166079_ok]
  decide +kernel
def t130010 : CertTree := (.conflictDup 0 2 8 11)
theorem t130010_ok : checkTreeNode 12 85 12 [1,11,4,10,8,0,6,0,7,2,3] [] [] t130010 = true := by
  decide +kernel
def t130009 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t130009_ok : checkTreeNode 12 85 12 [1,0,4,10,8,0,6,0,7,2,3] [11] [] t130009 = true := by
  decide +kernel
def t130008 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t130008_ok : checkTreeNode 12 85 12 [1,0,4,0,7,9,6,11,8,2,3] [] [] t130008 = true := by
  decide +kernel
def t130007 : CertTree := (.conflictDup 2 4 5 7)
theorem t130007_ok : checkTreeNode 12 85 12 [1,0,4,11,7,9,6,0,8,2,3] [] [] t130007 = true := by
  decide +kernel
def t130006 : CertTree := (.conflictDup 1 3 5 7)
theorem t130006_ok : checkTreeNode 12 85 12 [1,11,4,0,7,9,6,0,8,2,3] [] [] t130006 = true := by
  decide +kernel
def t130005 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t130005_ok : checkTreeNode 12 85 12 [1,0,4,0,7,9,6,0,8,2,3] [11] [] t130005 = true := by
  decide +kernel
def t130004 : CertTree := (.conflictDup 6 8 8 11)
theorem t130004_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,6,10,11,2,3] [] [] t130004 = true := by
  decide +kernel
def t130003 : CertTree := (.advance 1 3 t166078)
theorem t130003_ok : checkTreeNode 12 85 12 [1,8,4,0,7,11,6,10,0,2,3] [] [] t130003 = true := by
  dsimp only [t130003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166078_ok]
  decide +kernel
def t130002 : CertTree := (.advance 1 3 t166077)
theorem t130002_ok : checkTreeNode 12 85 12 [1,8,4,11,7,0,6,10,0,2,3] [] [] t130002 = true := by
  dsimp only [t130002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166077_ok]
  decide +kernel
def t130001 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130001_ok : checkTreeNode 12 85 12 [1,8,4,0,7,0,6,10,0,2,3] [11] [] t130001 = true := by
  decide +kernel
def t130000 : CertTree := (.conflictDup 5 7 8 11)
theorem t130000_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,6,0,11,2,3] [] [] t130000 = true := by
  decide +kernel
def t129999 : CertTree := (.conflictDup 4 6 6 8)
theorem t129999_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,6,11,0,2,3] [] [] t129999 = true := by
  decide +kernel
def t129998 : CertTree := (.conflictDup 1 4 4 7)
theorem t129998_ok : checkTreeNode 12 85 12 [1,8,4,11,7,10,6,0,0,2,3] [] [] t129998 = true := by
  decide +kernel
def t129997 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t129997_ok : checkTreeNode 12 85 12 [1,8,4,0,7,10,6,0,0,2,3] [11] [] t129997 = true := by
  decide +kernel
def t129996 : CertTree := (.branch false t166073 [(1,t166074),(4,t166075),(7,t166076)])
theorem t129996_ok : checkTreeNode 12 85 12 [1,0,4,7,0,9,6,0,8,2,3] [] [] t129996 = true := by
  dsimp only [t129996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166073_ok,t166074_ok,t166075_ok,t166076_ok]
  decide +kernel
def t129995 : CertTree := (.advance 0 3 t166072)
theorem t129995_ok : checkTreeNode 12 85 12 [1,7,4,0,9,0,6,10,0,2,3] [] [] t129995 = true := by
  dsimp only [t129995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166072_ok]
  decide +kernel
def t92375 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t92375_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,6,10,7,2,3] [] [] t92375 = true := by
  decide +kernel
def t92374 : CertTree := (.branch false t130017 [(1,t130018),(3,t130019),(7,t130020)])
theorem t92374_ok : checkTreeNode 12 85 11 [1,0,4,0,10,8,6,0,7,2,3] [] [] t92374 = true := by
  dsimp only [t92374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130017_ok,t130018_ok,t130019_ok,t130020_ok]
  decide +kernel
def t92373 : CertTree := (.conflictDup 2 4 5 7)
theorem t92373_ok : checkTreeNode 12 85 11 [1,0,4,10,0,8,6,0,7,2,3] [] [] t92373 = true := by
  decide +kernel
def t92372 : CertTree := (.conflictDup 1 3 5 7)
theorem t92372_ok : checkTreeNode 12 85 11 [1,10,4,0,0,8,6,0,7,2,3] [] [] t92372 = true := by
  decide +kernel
def t92371 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t92371_ok : checkTreeNode 12 85 11 [1,0,4,0,0,8,6,0,7,2,3] [10] [] t92371 = true := by
  decide +kernel
def t92370 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92370_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,6,10,7,2,3] [] [] t92370 = true := by
  decide +kernel
def t92369 : CertTree := (.branch false t130013 [(1,t130014),(3,t130015),(7,t130016)])
theorem t92369_ok : checkTreeNode 12 85 11 [1,0,4,0,8,10,6,0,7,2,3] [] [] t92369 = true := by
  dsimp only [t92369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130013_ok,t130014_ok,t130015_ok,t130016_ok]
  decide +kernel
def t92368 : CertTree := (.branch false t130009 [(1,t130010),(5,t130011),(7,t130012)])
theorem t92368_ok : checkTreeNode 12 85 11 [1,0,4,10,8,0,6,0,7,2,3] [] [] t92368 = true := by
  dsimp only [t92368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130009_ok,t130010_ok,t130011_ok,t130012_ok]
  decide +kernel
def t92367 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t92367_ok : checkTreeNode 12 85 11 [1,10,4,0,8,0,6,0,7,2,3] [] [] t92367 = true := by
  decide +kernel
def t92366 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t92366_ok : checkTreeNode 12 85 11 [1,0,4,0,8,0,6,0,7,2,3] [10] [] t92366 = true := by
  decide +kernel
def t92365 : CertTree := (.conflictDup 4 6 7 9)
theorem t92365_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,6,7,10,2,3] [] [] t92365 = true := by
  decide +kernel
def t92364 : CertTree := (.conflictDup 2 4 5 7)
theorem t92364_ok : checkTreeNode 12 85 11 [1,0,4,10,9,8,6,7,0,2,3] [] [] t92364 = true := by
  decide +kernel
def t92363 : CertTree := (.conflictDup 1 3 5 7)
theorem t92363_ok : checkTreeNode 12 85 11 [1,10,4,0,9,8,6,7,0,2,3] [] [] t92363 = true := by
  decide +kernel
def t92362 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92362_ok : checkTreeNode 12 85 11 [1,0,4,0,9,8,6,7,0,2,3] [10] [] t92362 = true := by
  decide +kernel
def t92361 : CertTree := (.conflictDup 5 7 8 11)
theorem t92361_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,6,7,10,2,3] [] [] t92361 = true := by
  decide +kernel
def t92360 : CertTree := (.conflictDup 2 5 5 8)
theorem t92360_ok : checkTreeNode 12 85 11 [1,0,4,10,8,9,6,7,0,2,3] [] [] t92360 = true := by
  decide +kernel
def t92359 : CertTree := (.conflictDup 0 3 5 7)
theorem t92359_ok : checkTreeNode 12 85 11 [1,10,4,0,8,9,6,7,0,2,3] [] [] t92359 = true := by
  decide +kernel
def t92358 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92358_ok : checkTreeNode 12 85 11 [1,0,4,0,8,9,6,7,0,2,3] [10] [] t92358 = true := by
  decide +kernel
def t92357 : CertTree := (.conflictDup 5 7 8 11)
theorem t92357_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,6,7,10,2,3] [] [] t92357 = true := by
  decide +kernel
def t92356 : CertTree := (.conflictDup 2 5 5 8)
theorem t92356_ok : checkTreeNode 12 85 11 [1,0,4,8,10,9,6,7,0,2,3] [] [] t92356 = true := by
  decide +kernel
def t92355 : CertTree := (.conflictDup 1 4 5 8)
theorem t92355_ok : checkTreeNode 12 85 11 [1,10,4,8,0,9,6,7,0,2,3] [] [] t92355 = true := by
  decide +kernel
def t92354 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92354_ok : checkTreeNode 12 85 11 [1,0,4,8,0,9,6,7,0,2,3] [10] [] t92354 = true := by
  decide +kernel
def t92353 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t92353_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,6,8,10,2,3] [] [] t92353 = true := by
  decide +kernel
def t92352 : CertTree := (.conflictDup 2 4 6 8)
theorem t92352_ok : checkTreeNode 12 85 11 [1,0,4,10,9,7,6,8,0,2,3] [] [] t92352 = true := by
  decide +kernel
def t92351 : CertTree := (.conflictDup 1 3 6 8)
theorem t92351_ok : checkTreeNode 12 85 11 [1,10,4,0,9,7,6,8,0,2,3] [] [] t92351 = true := by
  decide +kernel
def t92350 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92350_ok : checkTreeNode 12 85 11 [1,0,4,0,9,7,6,8,0,2,3] [10] [] t92350 = true := by
  decide +kernel
def t92349 : CertTree := (.conflictDup 4 7 7 10)
theorem t92349_ok : checkTreeNode 12 85 11 [1,0,4,0,8,7,6,10,9,2,3] [] [] t92349 = true := by
  decide +kernel
def t92348 : CertTree := (.conflictDup 2 4 8 11)
theorem t92348_ok : checkTreeNode 12 85 11 [1,0,4,10,8,7,6,0,9,2,3] [] [] t92348 = true := by
  decide +kernel
def t92347 : CertTree := (.conflictDup 1 3 8 11)
theorem t92347_ok : checkTreeNode 12 85 11 [1,10,4,0,8,7,6,0,9,2,3] [] [] t92347 = true := by
  decide +kernel
def t92346 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t92346_ok : checkTreeNode 12 85 11 [1,0,4,0,8,7,6,0,9,2,3] [10] [] t92346 = true := by
  decide +kernel
def t92345 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92345_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,6,10,9,2,3] [] [] t92345 = true := by
  decide +kernel
def t92344 : CertTree := (.dual 10001 [(1154,p 0x2e520e2106122082),(769,p 0x21080e1882)] [])
theorem t92344_ok : checkTreeNode 12 85 11 [1,0,4,8,10,7,6,0,9,2,3] [] [] t92344 = true := by
  decide +kernel
def t92343 : CertTree := (.conflictDup 1 3 8 11)
theorem t92343_ok : checkTreeNode 12 85 11 [1,10,4,8,0,7,6,0,9,2,3] [] [] t92343 = true := by
  decide +kernel
def t92342 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t92342_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,6,0,9,2,3] [10] [] t92342 = true := by
  decide +kernel
def t92341 : CertTree := (.conflictDup 6 8 8 11)
theorem t92341_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,6,9,10,2,3] [] [] t92341 = true := by
  decide +kernel
def t92340 : CertTree := (.conflictDup 2 5 5 8)
theorem t92340_ok : checkTreeNode 12 85 11 [1,0,4,8,10,7,6,9,0,2,3] [] [] t92340 = true := by
  decide +kernel
def t92339 : CertTree := (.conflictDup 0 3 6 8)
theorem t92339_ok : checkTreeNode 12 85 11 [1,10,4,8,0,7,6,9,0,2,3] [] [] t92339 = true := by
  decide +kernel
def t92338 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92338_ok : checkTreeNode 12 85 11 [1,0,4,8,0,7,6,9,0,2,3] [10] [] t92338 = true := by
  decide +kernel
def t92337 : CertTree := (.branch false t130005 [(1,t130006),(3,t130007),(7,t130008)])
theorem t92337_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,6,0,8,2,3] [] [] t92337 = true := by
  dsimp only [t92337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130005_ok,t130006_ok,t130007_ok,t130008_ok]
  decide +kernel
def t92336 : CertTree := (.conflictDup 5 7 8 11)
theorem t92336_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,6,8,10,2,3] [] [] t92336 = true := by
  decide +kernel
def t92335 : CertTree := (.conflictDup 2 4 6 8)
theorem t92335_ok : checkTreeNode 12 85 11 [1,0,4,10,7,9,6,8,0,2,3] [] [] t92335 = true := by
  decide +kernel
def t92334 : CertTree := (.conflictDup 1 3 6 8)
theorem t92334_ok : checkTreeNode 12 85 11 [1,10,4,0,7,9,6,8,0,2,3] [] [] t92334 = true := by
  decide +kernel
def t92333 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92333_ok : checkTreeNode 12 85 11 [1,0,4,0,7,9,6,8,0,2,3] [10] [] t92333 = true := by
  decide +kernel
def t92332 : CertTree := (.conflictDup 1 3 8 10)
theorem t92332_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,6,0,10,2,3] [] [] t92332 = true := by
  decide +kernel
def t92331 : CertTree := (.branch false t130001 [(3,t130002),(5,t130003),(8,t130004)])
theorem t92331_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,6,10,0,2,3] [] [] t92331 = true := by
  dsimp only [t92331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130001_ok,t130002_ok,t130003_ok,t130004_ok]
  decide +kernel
def t92330 : CertTree := (.branch false t129997 [(3,t129998),(7,t129999),(8,t130000)])
theorem t92330_ok : checkTreeNode 12 85 11 [1,8,4,0,7,10,6,0,0,2,3] [] [] t92330 = true := by
  dsimp only [t92330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129997_ok,t129998_ok,t129999_ok,t130000_ok]
  decide +kernel
def t92329 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t92329_ok : checkTreeNode 12 85 11 [1,8,4,10,7,0,6,0,0,2,3] [] [] t92329 = true := by
  decide +kernel
def t92328 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92328_ok : checkTreeNode 12 85 11 [1,8,4,0,7,0,6,0,0,2,3] [10] [] t92328 = true := by
  decide +kernel
def t92327 : CertTree := (.advance 2 4 t129996)
theorem t92327_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,6,0,8,2,3] [] [] t92327 = true := by
  dsimp only [t92327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129996_ok]
  decide +kernel
def t92326 : CertTree := (.conflictDup 5 7 8 11)
theorem t92326_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,6,8,10,2,3] [] [] t92326 = true := by
  decide +kernel
def t92325 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t92325_ok : checkTreeNode 12 85 11 [1,0,4,7,10,9,6,8,0,2,3] [] [] t92325 = true := by
  decide +kernel
def t92324 : CertTree := (.conflictDup 1 3 6 8)
theorem t92324_ok : checkTreeNode 12 85 11 [1,10,4,7,0,9,6,8,0,2,3] [] [] t92324 = true := by
  decide +kernel
def t92323 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92323_ok : checkTreeNode 12 85 11 [1,0,4,7,0,9,6,8,0,2,3] [10] [] t92323 = true := by
  decide +kernel
def t92322 : CertTree := (.conflictDup 6 8 8 11)
theorem t92322_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,6,9,10,2,3] [] [] t92322 = true := by
  decide +kernel
def t92321 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t92321_ok : checkTreeNode 12 85 11 [1,0,4,7,10,8,6,9,0,2,3] [] [] t92321 = true := by
  decide +kernel
def t92320 : CertTree := (.conflictDup 0 3 6 8)
theorem t92320_ok : checkTreeNode 12 85 11 [1,10,4,7,0,8,6,9,0,2,3] [] [] t92320 = true := by
  decide +kernel
def t92319 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92319_ok : checkTreeNode 12 85 11 [1,0,4,7,0,8,6,9,0,2,3] [10] [] t92319 = true := by
  decide +kernel
def t92318 : CertTree := (.conflictDup 0 3 8 10)
theorem t92318_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,6,0,10,2,3] [] [] t92318 = true := by
  decide +kernel
def t92317 : CertTree := (.advance 1 3 t129995)
theorem t92317_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,6,10,0,2,3] [] [] t92317 = true := by
  dsimp only [t92317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129995_ok]
  decide +kernel
def t92316 : CertTree := (.dual 10000 [(3333,p 0x5d12107122106),(3334,p 0x84202108)] [])
theorem t92316_ok : checkTreeNode 12 85 11 [1,7,4,0,9,10,6,0,0,2,3] [] [] t92316 = true := by
  decide +kernel
def t92315 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t92315_ok : checkTreeNode 12 85 11 [1,7,4,10,9,0,6,0,0,2,3] [] [] t92315 = true := by
  decide +kernel
def t92314 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92314_ok : checkTreeNode 12 85 11 [1,7,4,0,9,0,6,0,0,2,3] [10] [] t92314 = true := by
  decide +kernel
def t55906 : CertTree := (.branch false t92371 [(1,t92372),(3,t92373),(4,t92374),(7,t92375)])
theorem t55906_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,0,7,2,3] [] [] t55906 = true := by
  dsimp only [t55906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92371_ok,t92372_ok,t92373_ok,t92374_ok,t92375_ok]
  decide +kernel
def t55905 : CertTree := (.branch false t92366 [(1,t92367),(3,t92368),(5,t92369),(7,t92370)])
theorem t55905_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,0,7,2,3] [] [] t55905 = true := by
  dsimp only [t55905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92366_ok,t92367_ok,t92368_ok,t92369_ok,t92370_ok]
  decide +kernel
def t55904 : CertTree := (.conflictDup 5 7 8 11)
theorem t55904_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,7,9,2,3] [] [] t55904 = true := by
  decide +kernel
def t55903 : CertTree := (.branch false t92362 [(1,t92363),(3,t92364),(8,t92365)])
theorem t55903_ok : checkTreeNode 12 85 10 [1,0,4,0,9,8,6,7,0,2,3] [] [] t55903 = true := by
  dsimp only [t55903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92362_ok,t92363_ok,t92364_ok,t92365_ok]
  decide +kernel
def t55902 : CertTree := (.conflictDup 2 4 6 8)
theorem t55902_ok : checkTreeNode 12 85 10 [1,0,4,9,0,8,6,7,0,2,3] [] [] t55902 = true := by
  decide +kernel
def t55901 : CertTree := (.conflictDup 1 3 6 8)
theorem t55901_ok : checkTreeNode 12 85 10 [1,9,4,0,0,8,6,7,0,2,3] [] [] t55901 = true := by
  decide +kernel
def t55900 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55900_ok : checkTreeNode 12 85 10 [1,0,4,0,0,8,6,7,0,2,3] [9] [] t55900 = true := by
  decide +kernel
def t55899 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55899_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,7,9,2,3] [] [] t55899 = true := by
  decide +kernel
def t55898 : CertTree := (.branch false t92358 [(1,t92359),(3,t92360),(8,t92361)])
theorem t55898_ok : checkTreeNode 12 85 10 [1,0,4,0,8,9,6,7,0,2,3] [] [] t55898 = true := by
  dsimp only [t55898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92358_ok,t92359_ok,t92360_ok,t92361_ok]
  decide +kernel
def t55897 : CertTree := (.conflictDup 2 4 6 8)
theorem t55897_ok : checkTreeNode 12 85 10 [1,0,4,9,8,0,6,7,0,2,3] [] [] t55897 = true := by
  decide +kernel
def t55896 : CertTree := (.conflictDup 1 3 6 8)
theorem t55896_ok : checkTreeNode 12 85 10 [1,9,4,0,8,0,6,7,0,2,3] [] [] t55896 = true := by
  decide +kernel
def t55895 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55895_ok : checkTreeNode 12 85 10 [1,0,4,0,8,0,6,7,0,2,3] [9] [] t55895 = true := by
  decide +kernel
def t55894 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55894_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,6,7,9,2,3] [] [] t55894 = true := by
  decide +kernel
def t55893 : CertTree := (.branch false t92354 [(1,t92355),(4,t92356),(8,t92357)])
theorem t55893_ok : checkTreeNode 12 85 10 [1,0,4,8,0,9,6,7,0,2,3] [] [] t55893 = true := by
  dsimp only [t55893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92354_ok,t92355_ok,t92356_ok,t92357_ok]
  decide +kernel
def t55892 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55892_ok : checkTreeNode 12 85 10 [1,0,4,8,9,0,6,7,0,2,3] [] [] t55892 = true := by
  decide +kernel
def t55891 : CertTree := (.conflictDup 1 3 6 8)
theorem t55891_ok : checkTreeNode 12 85 10 [1,9,4,8,0,0,6,7,0,2,3] [] [] t55891 = true := by
  decide +kernel
def t55890 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55890_ok : checkTreeNode 12 85 10 [1,0,4,8,0,0,6,7,0,2,3] [9] [] t55890 = true := by
  decide +kernel
def t55889 : CertTree := (.conflictDup 6 8 8 11)
theorem t55889_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,6,8,9,2,3] [] [] t55889 = true := by
  decide +kernel
def t55888 : CertTree := (.branch false t92350 [(1,t92351),(3,t92352),(8,t92353)])
theorem t55888_ok : checkTreeNode 12 85 10 [1,0,4,0,9,7,6,8,0,2,3] [] [] t55888 = true := by
  dsimp only [t55888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92350_ok,t92351_ok,t92352_ok,t92353_ok]
  decide +kernel
def t55887 : CertTree := (.conflictDup 2 4 5 7)
theorem t55887_ok : checkTreeNode 12 85 10 [1,0,4,9,0,7,6,8,0,2,3] [] [] t55887 = true := by
  decide +kernel
def t55886 : CertTree := (.conflictDup 0 3 6 8)
theorem t55886_ok : checkTreeNode 12 85 10 [1,9,4,0,0,7,6,8,0,2,3] [] [] t55886 = true := by
  decide +kernel
def t55885 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55885_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,6,8,0,2,3] [9] [] t55885 = true := by
  decide +kernel
def t55884 : CertTree := (.branch false t92346 [(1,t92347),(3,t92348),(7,t92349)])
theorem t55884_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,6,0,9,2,3] [] [] t55884 = true := by
  dsimp only [t55884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92346_ok,t92347_ok,t92348_ok,t92349_ok]
  decide +kernel
def t55883 : CertTree := (.conflictDup 4 6 6 8)
theorem t55883_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,6,9,0,2,3] [] [] t55883 = true := by
  decide +kernel
def t55882 : CertTree := (.conflictDup 2 4 5 7)
theorem t55882_ok : checkTreeNode 12 85 10 [1,0,4,9,8,7,6,0,0,2,3] [] [] t55882 = true := by
  decide +kernel
def t55881 : CertTree := (.conflictDup 1 3 5 7)
theorem t55881_ok : checkTreeNode 12 85 10 [1,9,4,0,8,7,6,0,0,2,3] [] [] t55881 = true := by
  decide +kernel
def t55880 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55880_ok : checkTreeNode 12 85 10 [1,0,4,0,8,7,6,0,0,2,3] [9] [] t55880 = true := by
  decide +kernel
def t55879 : CertTree := (.branch false t92342 [(1,t92343),(4,t92344),(7,t92345)])
theorem t55879_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,6,0,9,2,3] [] [] t55879 = true := by
  dsimp only [t55879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92342_ok,t92343_ok,t92344_ok,t92345_ok]
  decide +kernel
def t55878 : CertTree := (.branch false t92338 [(1,t92339),(4,t92340),(8,t92341)])
theorem t55878_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,6,9,0,2,3] [] [] t55878 = true := by
  dsimp only [t55878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92338_ok,t92339_ok,t92340_ok,t92341_ok]
  decide +kernel
def t55877 : CertTree := (.dual 10000 [(106,p 0x5d72d0716830b414420821031e3882),(639,p 0x175cb41c420c2105162882),(851,p 0x5d121070e1882),(106,p 0x25290a1082)] [])
theorem t55877_ok : checkTreeNode 12 85 10 [1,0,4,8,9,7,6,0,0,2,3] [] [] t55877 = true := by
  decide +kernel
def t55876 : CertTree := (.conflictDup 1 3 5 7)
theorem t55876_ok : checkTreeNode 12 85 10 [1,9,4,8,0,7,6,0,0,2,3] [] [] t55876 = true := by
  decide +kernel
def t55875 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55875_ok : checkTreeNode 12 85 10 [1,0,4,8,0,7,6,0,0,2,3] [9] [] t55875 = true := by
  decide +kernel
def t55874 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55874_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,9,8,2,3] [] [] t55874 = true := by
  decide +kernel
def t55873 : CertTree := (.advance 8 10 t92337)
theorem t55873_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,6,0,8,2,3] [] [] t55873 = true := by
  dsimp only [t55873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92337_ok]
  decide +kernel
def t55872 : CertTree := (.conflictDup 2 4 8 11)
theorem t55872_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,6,0,8,2,3] [] [] t55872 = true := by
  decide +kernel
def t55871 : CertTree := (.conflictDup 1 3 8 11)
theorem t55871_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,6,0,8,2,3] [] [] t55871 = true := by
  decide +kernel
def t55870 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t55870_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,0,8,2,3] [9] [] t55870 = true := by
  decide +kernel
def t55869 : CertTree := (.conflictDup 6 8 8 11)
theorem t55869_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,8,9,2,3] [] [] t55869 = true := by
  decide +kernel
def t55868 : CertTree := (.branch false t92333 [(1,t92334),(3,t92335),(8,t92336)])
theorem t55868_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,6,8,0,2,3] [] [] t55868 = true := by
  dsimp only [t55868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92333_ok,t92334_ok,t92335_ok,t92336_ok]
  decide +kernel
def t55867 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55867_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,6,8,0,2,3] [] [] t55867 = true := by
  decide +kernel
def t55866 : CertTree := (.conflictDup 0 3 6 8)
theorem t55866_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,6,8,0,2,3] [] [] t55866 = true := by
  decide +kernel
def t55865 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55865_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,6,8,0,2,3] [9] [] t55865 = true := by
  decide +kernel
def t55864 : CertTree := (.conflictDup 5 7 8 11)
theorem t55864_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,6,0,9,2,3] [] [] t55864 = true := by
  decide +kernel
def t55863 : CertTree := (.conflictDup 4 6 6 8)
theorem t55863_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,6,9,0,2,3] [] [] t55863 = true := by
  decide +kernel
def t55862 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55862_ok : checkTreeNode 12 85 10 [1,0,4,9,7,8,6,0,0,2,3] [] [] t55862 = true := by
  decide +kernel
def t55861 : CertTree := (.conflictDup 0 3 5 7)
theorem t55861_ok : checkTreeNode 12 85 10 [1,9,4,0,7,8,6,0,0,2,3] [] [] t55861 = true := by
  decide +kernel
def t55860 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55860_ok : checkTreeNode 12 85 10 [1,0,4,0,7,8,6,0,0,2,3] [9] [] t55860 = true := by
  decide +kernel
def t55859 : CertTree := (.branch false t92328 [(3,t92329),(5,t92330),(7,t92331),(8,t92332)])
theorem t55859_ok : checkTreeNode 12 85 10 [1,8,4,0,7,0,6,0,0,2,3] [] [] t55859 = true := by
  dsimp only [t55859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92328_ok,t92329_ok,t92330_ok,t92331_ok,t92332_ok]
  decide +kernel
def t55858 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55858_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,6,9,8,2,3] [] [] t55858 = true := by
  decide +kernel
def t55857 : CertTree := (.advance 8 10 t92327)
theorem t55857_ok : checkTreeNode 12 85 10 [1,0,4,7,0,9,6,0,8,2,3] [] [] t55857 = true := by
  dsimp only [t55857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92327_ok]
  decide +kernel
def t55856 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t55856_ok : checkTreeNode 12 85 10 [1,0,4,7,9,0,6,0,8,2,3] [] [] t55856 = true := by
  decide +kernel
def t55855 : CertTree := (.conflictDup 1 3 8 11)
theorem t55855_ok : checkTreeNode 12 85 10 [1,9,4,7,0,0,6,0,8,2,3] [] [] t55855 = true := by
  decide +kernel
def t55854 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t55854_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,6,0,8,2,3] [9] [] t55854 = true := by
  decide +kernel
def t55853 : CertTree := (.conflictDup 6 8 8 11)
theorem t55853_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,6,8,9,2,3] [] [] t55853 = true := by
  decide +kernel
def t55852 : CertTree := (.branch false t92323 [(1,t92324),(4,t92325),(8,t92326)])
theorem t55852_ok : checkTreeNode 12 85 10 [1,0,4,7,0,9,6,8,0,2,3] [] [] t55852 = true := by
  dsimp only [t55852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92323_ok,t92324_ok,t92325_ok,t92326_ok]
  decide +kernel
def t55851 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55851_ok : checkTreeNode 12 85 10 [1,0,4,7,9,0,6,8,0,2,3] [] [] t55851 = true := by
  decide +kernel
def t55850 : CertTree := (.conflictDup 0 3 6 8)
theorem t55850_ok : checkTreeNode 12 85 10 [1,9,4,7,0,0,6,8,0,2,3] [] [] t55850 = true := by
  decide +kernel
def t55849 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55849_ok : checkTreeNode 12 85 10 [1,0,4,7,0,0,6,8,0,2,3] [9] [] t55849 = true := by
  decide +kernel
def t55848 : CertTree := (.conflictDup 5 7 8 11)
theorem t55848_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,6,0,9,2,3] [] [] t55848 = true := by
  decide +kernel
def t55847 : CertTree := (.branch false t92319 [(1,t92320),(4,t92321),(8,t92322)])
theorem t55847_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,6,9,0,2,3] [] [] t55847 = true := by
  dsimp only [t55847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92319_ok,t92320_ok,t92321_ok,t92322_ok]
  decide +kernel
def t55846 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55846_ok : checkTreeNode 12 85 10 [1,0,4,7,9,8,6,0,0,2,3] [] [] t55846 = true := by
  decide +kernel
def t55845 : CertTree := (.conflictDup 0 3 5 7)
theorem t55845_ok : checkTreeNode 12 85 10 [1,9,4,7,0,8,6,0,0,2,3] [] [] t55845 = true := by
  decide +kernel
def t55844 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55844_ok : checkTreeNode 12 85 10 [1,0,4,7,0,8,6,0,0,2,3] [9] [] t55844 = true := by
  decide +kernel
def t55843 : CertTree := (.conflictDup 1 3 8 10)
theorem t55843_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,6,0,9,2,3] [] [] t55843 = true := by
  decide +kernel
def t55842 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t55842_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,6,9,0,2,3] [] [] t55842 = true := by
  decide +kernel
def t55841 : CertTree := (.dual 10000 [(3333,p 0x1744841c6922106),(3334,p 0x2108162108)] [])
theorem t55841_ok : checkTreeNode 12 85 10 [1,7,4,0,0,9,6,0,0,2,3] [] [] t55841 = true := by
  decide +kernel
def t55840 : CertTree := (.branch false t92314 [(3,t92315),(5,t92316),(7,t92317),(8,t92318)])
theorem t55840_ok : checkTreeNode 12 85 10 [1,7,4,0,9,0,6,0,0,2,3] [] [] t55840 = true := by
  dsimp only [t55840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92314_ok,t92315_ok,t92316_ok,t92317_ok,t92318_ok]
  decide +kernel
def t55839 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t55839_ok : checkTreeNode 12 85 10 [1,7,4,9,0,0,6,0,0,2,3] [] [] t55839 = true := by
  decide +kernel
def t55838 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t55838_ok : checkTreeNode 12 85 10 [1,7,4,0,0,0,6,0,0,2,3] [9] [] t55838 = true := by
  decide +kernel
def t29931 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29931_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,8,7,2,3] [] [] t29931 = true := by
  decide +kernel
def t29930 : CertTree := (.advance 8 10 t55906)
theorem t29930_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,6,0,7,2,3] [] [] t29930 = true := by
  dsimp only [t29930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55906_ok]
  decide +kernel
def t29929 : CertTree := (.advance 8 10 t55905)
theorem t29929_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,6,0,7,2,3] [] [] t29929 = true := by
  dsimp only [t29929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55905_ok]
  decide +kernel
def t29928 : CertTree := (.conflictDup 2 4 8 11)
theorem t29928_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,6,0,7,2,3] [] [] t29928 = true := by
  decide +kernel
def t29927 : CertTree := (.conflictDup 1 3 8 11)
theorem t29927_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,6,0,7,2,3] [] [] t29927 = true := by
  decide +kernel
def t29926 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t29926_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,0,7,2,3] [8] [] t29926 = true := by
  decide +kernel
def t29925 : CertTree := (.conflictDup 6 8 8 11)
theorem t29925_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,7,8,2,3] [] [] t29925 = true := by
  decide +kernel
def t29924 : CertTree := (.branch false t55900 [(1,t55901),(3,t55902),(4,t55903),(8,t55904)])
theorem t29924_ok : checkTreeNode 12 85 9 [1,0,4,0,0,8,6,7,0,2,3] [] [] t29924 = true := by
  dsimp only [t29924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55900_ok,t55901_ok,t55902_ok,t55903_ok,t55904_ok]
  decide +kernel
def t29923 : CertTree := (.branch false t55895 [(1,t55896),(3,t55897),(5,t55898),(8,t55899)])
theorem t29923_ok : checkTreeNode 12 85 9 [1,0,4,0,8,0,6,7,0,2,3] [] [] t29923 = true := by
  dsimp only [t29923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55895_ok,t55896_ok,t55897_ok,t55898_ok,t55899_ok]
  decide +kernel
def t29922 : CertTree := (.branch false t55890 [(1,t55891),(4,t55892),(5,t55893),(8,t55894)])
theorem t29922_ok : checkTreeNode 12 85 9 [1,0,4,8,0,0,6,7,0,2,3] [] [] t29922 = true := by
  dsimp only [t29922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55890_ok,t55891_ok,t55892_ok,t55893_ok,t55894_ok]
  decide +kernel
def t29921 : CertTree := (.conflictDup 0 3 6 8)
theorem t29921_ok : checkTreeNode 12 85 9 [1,8,4,0,0,0,6,7,0,2,3] [] [] t29921 = true := by
  decide +kernel
def t29920 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29920_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,7,0,2,3] [8] [] t29920 = true := by
  decide +kernel
def t29919 : CertTree := (.conflictDup 5 7 8 11)
theorem t29919_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,6,0,8,2,3] [] [] t29919 = true := by
  decide +kernel
def t29918 : CertTree := (.branch false t55885 [(1,t55886),(3,t55887),(4,t55888),(8,t55889)])
theorem t29918_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,6,8,0,2,3] [] [] t29918 = true := by
  dsimp only [t29918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55885_ok,t55886_ok,t55887_ok,t55888_ok,t55889_ok]
  decide +kernel
def t29917 : CertTree := (.branch false t55880 [(1,t55881),(3,t55882),(7,t55883),(8,t55884)])
theorem t29917_ok : checkTreeNode 12 85 9 [1,0,4,0,8,7,6,0,0,2,3] [] [] t29917 = true := by
  dsimp only [t29917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55880_ok,t55881_ok,t55882_ok,t55883_ok,t55884_ok]
  decide +kernel
def t29916 : CertTree := (.branch false t55875 [(1,t55876),(4,t55877),(7,t55878),(8,t55879)])
theorem t29916_ok : checkTreeNode 12 85 9 [1,0,4,8,0,7,6,0,0,2,3] [] [] t29916 = true := by
  dsimp only [t29916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55875_ok,t55876_ok,t55877_ok,t55878_ok,t55879_ok]
  decide +kernel
def t29915 : CertTree := (.conflictDup 0 3 5 7)
theorem t29915_ok : checkTreeNode 12 85 9 [1,8,4,0,0,7,6,0,0,2,3] [] [] t29915 = true := by
  decide +kernel
def t29914 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t29914_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,6,0,0,2,3] [8] [] t29914 = true := by
  decide +kernel
def t29913 : CertTree := (.branch false t55870 [(1,t55871),(3,t55872),(5,t55873),(7,t55874)])
theorem t29913_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,6,0,8,2,3] [] [] t29913 = true := by
  dsimp only [t29913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55870_ok,t55871_ok,t55872_ok,t55873_ok,t55874_ok]
  decide +kernel
def t29912 : CertTree := (.branch false t55865 [(1,t55866),(3,t55867),(5,t55868),(8,t55869)])
theorem t29912_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,6,8,0,2,3] [] [] t29912 = true := by
  dsimp only [t29912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55865_ok,t55866_ok,t55867_ok,t55868_ok,t55869_ok]
  decide +kernel
def t29911 : CertTree := (.branch false t55860 [(1,t55861),(3,t55862),(7,t55863),(8,t55864)])
theorem t29911_ok : checkTreeNode 12 85 9 [1,0,4,0,7,8,6,0,0,2,3] [] [] t29911 = true := by
  dsimp only [t29911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55860_ok,t55861_ok,t55862_ok,t55863_ok,t55864_ok]
  decide +kernel
def t29910 : CertTree := (.dual 9999 [(1000,p 0xbae5a0e44731439881cc3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t29910_ok : checkTreeNode 12 85 9 [1,0,4,8,7,0,6,0,0,2,3] [] [] t29910 = true := by
  decide +kernel
def t29909 : CertTree := (.advance 0 2 t55859)
theorem t29909_ok : checkTreeNode 12 85 9 [1,8,4,0,7,0,6,0,0,2,3] [] [] t29909 = true := by
  dsimp only [t29909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55859_ok]
  decide +kernel
def t29908 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29908_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,6,0,0,2,3] [8] [] t29908 = true := by
  decide +kernel
def t29907 : CertTree := (.branch false t55854 [(1,t55855),(4,t55856),(5,t55857),(7,t55858)])
theorem t29907_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,6,0,8,2,3] [] [] t29907 = true := by
  dsimp only [t29907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55854_ok,t55855_ok,t55856_ok,t55857_ok,t55858_ok]
  decide +kernel
def t29906 : CertTree := (.branch false t55849 [(1,t55850),(4,t55851),(5,t55852),(8,t55853)])
theorem t29906_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,6,8,0,2,3] [] [] t29906 = true := by
  dsimp only [t29906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55849_ok,t55850_ok,t55851_ok,t55852_ok,t55853_ok]
  decide +kernel
def t29905 : CertTree := (.branch false t55844 [(1,t55845),(4,t55846),(7,t55847),(8,t55848)])
theorem t29905_ok : checkTreeNode 12 85 9 [1,0,4,7,0,8,6,0,0,2,3] [] [] t29905 = true := by
  dsimp only [t29905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55844_ok,t55845_ok,t55846_ok,t55847_ok,t55848_ok]
  decide +kernel
def t29904 : CertTree := (.dual 9999 [(1000,p 0xbae5a0e44731439881cc3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t29904_ok : checkTreeNode 12 85 9 [1,0,4,7,8,0,6,0,0,2,3] [] [] t29904 = true := by
  decide +kernel
def t29903 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t29903_ok : checkTreeNode 12 85 9 [1,8,4,7,0,0,6,0,0,2,3] [] [] t29903 = true := by
  decide +kernel
def t29902 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t29902_ok : checkTreeNode 12 85 9 [1,0,4,7,0,0,6,0,0,2,3] [8] [] t29902 = true := by
  decide +kernel
def t29901 : CertTree := (.branch false t55838 [(3,t55839),(4,t55840),(5,t55841),(7,t55842),(8,t55843)])
theorem t29901_ok : checkTreeNode 12 85 9 [1,7,4,0,0,0,6,0,0,2,3] [] [] t29901 = true := by
  dsimp only [t29901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55838_ok,t55839_ok,t55840_ok,t55841_ok,t55842_ok,t55843_ok]
  decide +kernel
def t15191 : CertTree := (.branch false t29926 [(1,t29927),(3,t29928),(4,t29929),(5,t29930),(7,t29931)])
theorem t15191_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,0,7,2,3] [] [] t15191 = true := by
  dsimp only [t15191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29926_ok,t29927_ok,t29928_ok,t29929_ok,t29930_ok,t29931_ok]
  decide +kernel
def t15190 : CertTree := (.branch false t29920 [(1,t29921),(3,t29922),(4,t29923),(5,t29924),(8,t29925)])
theorem t15190_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,7,0,2,3] [] [] t15190 = true := by
  dsimp only [t15190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29920_ok,t29921_ok,t29922_ok,t29923_ok,t29924_ok,t29925_ok]
  decide +kernel
def t15189 : CertTree := (.branch false t29914 [(1,t29915),(3,t29916),(4,t29917),(7,t29918),(8,t29919)])
theorem t15189_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,6,0,0,2,3] [] [] t15189 = true := by
  dsimp only [t15189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29914_ok,t29915_ok,t29916_ok,t29917_ok,t29918_ok,t29919_ok]
  decide +kernel
def t15188 : CertTree := (.branch false t29908 [(1,t29909),(3,t29910),(5,t29911),(7,t29912),(8,t29913)])
theorem t15188_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,6,0,0,2,3] [] [] t15188 = true := by
  dsimp only [t15188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29908_ok,t29909_ok,t29910_ok,t29911_ok,t29912_ok,t29913_ok]
  decide +kernel
def t15187 : CertTree := (.branch false t29902 [(1,t29903),(4,t29904),(5,t29905),(7,t29906),(8,t29907)])
theorem t15187_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,6,0,0,2,3] [] [] t15187 = true := by
  dsimp only [t15187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29902_ok,t29903_ok,t29904_ok,t29905_ok,t29906_ok,t29907_ok]
  decide +kernel
def t15186 : CertTree := (.advance 0 2 t29901)
theorem t15186_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,6,0,0,2,3] [] [] t15186 = true := by
  dsimp only [t15186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29901_ok]
  decide +kernel
def t15185 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t15185_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,0,0,2,3] [7] [] t15185 = true := by
  decide +kernel
def t7150 : CertTree := (.branch false t15185 [(1,t15186),(3,t15187),(4,t15188),(5,t15189),(7,t15190),(8,t15191)])
theorem t7150_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,0,0,2,3] [] [] t7150 = true := by
  dsimp only [t7150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15185_ok,t15186_ok,t15187_ok,t15188_ok,t15189_ok,t15190_ok,t15191_ok]
  decide +kernel
end Pure12L85
