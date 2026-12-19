import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198899 : CertTree := (.conflictDup 3 6 7 10)
theorem t198899_ok : checkTreeNode 12 85 14 [2,1,0,10,9,6,8,13,5,7,4] [] [] t198899 = true := by
  decide +kernel
def t198898 : CertTree := (.conflictDup 0 3 8 11)
theorem t198898_ok : checkTreeNode 12 85 14 [2,1,13,10,9,6,8,0,5,7,4] [] [] t198898 = true := by
  decide +kernel
def t198897 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198897_ok : checkTreeNode 12 85 14 [2,1,0,10,9,6,8,0,5,7,4] [13] [] t198897 = true := by
  decide +kernel
def t198896 : CertTree := (.conflictDup 3 5 7 9)
theorem t198896_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,9,13,5,7,4] [] [] t198896 = true := by
  decide +kernel
def t198895 : CertTree := (.conflictDup 0 3 8 11)
theorem t198895_ok : checkTreeNode 12 85 14 [2,1,13,10,8,6,9,0,5,7,4] [] [] t198895 = true := by
  decide +kernel
def t198894 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198894_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,9,0,5,7,4] [13] [] t198894 = true := by
  decide +kernel
def t198893 : CertTree := (.conflictDup 3 6 6 8)
theorem t198893_ok : checkTreeNode 12 85 14 [2,1,0,9,8,6,13,10,5,7,4] [] [] t198893 = true := by
  decide +kernel
def t198892 : CertTree := (.conflictDup 0 3 8 11)
theorem t198892_ok : checkTreeNode 12 85 14 [2,1,13,9,8,6,0,10,5,7,4] [] [] t198892 = true := by
  decide +kernel
def t198891 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198891_ok : checkTreeNode 12 85 14 [2,1,0,9,8,6,0,10,5,7,4] [13] [] t198891 = true := by
  decide +kernel
def t180571 : CertTree := (.branch false t198897 [(2,t198898),(7,t198899)])
theorem t180571_ok : checkTreeNode 12 85 13 [2,1,0,10,9,6,8,0,5,7,4] [] [] t180571 = true := by
  dsimp only [t180571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198897_ok,t198898_ok,t198899_ok]
  decide +kernel
def t180570 : CertTree := (.branch false t198894 [(2,t198895),(7,t198896)])
theorem t180570_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,9,0,5,7,4] [] [] t180570 = true := by
  dsimp only [t180570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198894_ok,t198895_ok,t198896_ok]
  decide +kernel
def t180569 : CertTree := (.branch false t198891 [(2,t198892),(6,t198893)])
theorem t180569_ok : checkTreeNode 12 85 13 [2,1,0,9,8,6,0,10,5,7,4] [] [] t180569 = true := by
  dsimp only [t180569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198891_ok,t198892_ok,t198893_ok]
  decide +kernel
def t149195 : CertTree := (.advance 8 10 t180571)
theorem t149195_ok : checkTreeNode 12 85 12 [2,1,0,10,9,6,8,0,5,7,4] [] [] t149195 = true := by
  dsimp only [t149195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180571_ok]
  decide +kernel
def t149194 : CertTree := (.advance 8 10 t180570)
theorem t149194_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,9,0,5,7,4] [] [] t149194 = true := by
  dsimp only [t149194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180570_ok]
  decide +kernel
def t149193 : CertTree := (.advance 8 10 t180569)
theorem t149193_ok : checkTreeNode 12 85 12 [2,1,0,9,8,6,0,10,5,7,4] [] [] t149193 = true := by
  dsimp only [t149193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180569_ok]
  decide +kernel
def t149192 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t149192_ok : checkTreeNode 12 85 12 [2,1,9,0,8,6,7,0,5,11,4] [] [] t149192 = true := by
  decide +kernel
def t149191 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t149191_ok : checkTreeNode 12 85 12 [2,1,9,0,8,6,7,11,5,0,4] [] [] t149191 = true := by
  decide +kernel
def t149190 : CertTree := (.conflictDup 1 4 4 7)
theorem t149190_ok : checkTreeNode 12 85 12 [2,1,9,11,8,6,7,0,5,0,4] [] [] t149190 = true := by
  decide +kernel
def t149189 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t149189_ok : checkTreeNode 12 85 12 [2,1,9,0,8,6,7,0,5,0,4] [11] [] t149189 = true := by
  decide +kernel
def t110035 : CertTree := (.conflictDup 4 6 7 9)
theorem t110035_ok : checkTreeNode 12 85 11 [2,1,0,0,9,6,8,10,5,7,4] [] [] t110035 = true := by
  decide +kernel
def t110034 : CertTree := (.advance 9 11 t149195)
theorem t110034_ok : checkTreeNode 12 85 11 [2,1,0,10,9,6,8,0,5,7,4] [] [] t110034 = true := by
  dsimp only [t110034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149195_ok]
  decide +kernel
def t110033 : CertTree := (.conflictDup 1 3 9 11)
theorem t110033_ok : checkTreeNode 12 85 11 [2,1,10,0,9,6,8,0,5,7,4] [] [] t110033 = true := by
  decide +kernel
def t110032 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110032_ok : checkTreeNode 12 85 11 [2,1,0,0,9,6,8,0,5,7,4] [10] [] t110032 = true := by
  decide +kernel
def t110031 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t110031_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,8,10,5,7,4] [] [] t110031 = true := by
  decide +kernel
def t110030 : CertTree := (.conflictDup 4 6 8 11)
theorem t110030_ok : checkTreeNode 12 85 11 [2,1,0,9,10,6,8,0,5,7,4] [] [] t110030 = true := by
  decide +kernel
def t110029 : CertTree := (.conflictDup 1 3 9 11)
theorem t110029_ok : checkTreeNode 12 85 11 [2,1,10,9,0,6,8,0,5,7,4] [] [] t110029 = true := by
  decide +kernel
def t110028 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110028_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,8,0,5,7,4] [10] [] t110028 = true := by
  decide +kernel
def t110027 : CertTree := (.conflictDup 5 7 7 9)
theorem t110027_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,9,10,5,7,4] [] [] t110027 = true := by
  decide +kernel
def t110026 : CertTree := (.advance 9 11 t149194)
theorem t110026_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,9,0,5,7,4] [] [] t110026 = true := by
  dsimp only [t110026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149194_ok]
  decide +kernel
def t110025 : CertTree := (.conflictDup 1 3 9 11)
theorem t110025_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,9,0,5,7,4] [] [] t110025 = true := by
  decide +kernel
def t110024 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110024_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,9,0,5,7,4] [10] [] t110024 = true := by
  decide +kernel
def t110023 : CertTree := (.advance 9 11 t149193)
theorem t110023_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,10,5,7,4] [] [] t110023 = true := by
  dsimp only [t110023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149193_ok]
  decide +kernel
def t110022 : CertTree := (.conflictDup 5 7 8 11)
theorem t110022_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,10,0,5,7,4] [] [] t110022 = true := by
  decide +kernel
def t110021 : CertTree := (.conflictDup 1 3 9 11)
theorem t110021_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,0,0,5,7,4] [] [] t110021 = true := by
  decide +kernel
def t110020 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110020_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,0,5,7,4] [10] [] t110020 = true := by
  decide +kernel
def t110019 : CertTree := (.conflictDup 5 7 8 11)
theorem t110019_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,10,9,5,7,4] [] [] t110019 = true := by
  decide +kernel
def t110018 : CertTree := (.conflictDup 4 6 8 11)
theorem t110018_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,0,9,5,7,4] [] [] t110018 = true := by
  decide +kernel
def t110017 : CertTree := (.conflictDup 1 3 9 11)
theorem t110017_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,0,9,5,7,4] [] [] t110017 = true := by
  decide +kernel
def t110016 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110016_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,9,5,7,4] [10] [] t110016 = true := by
  decide +kernel
def t110015 : CertTree := (.conflictDup 5 7 7 9)
theorem t110015_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,10,5,7,4] [] [] t110015 = true := by
  decide +kernel
def t110014 : CertTree := (.conflictDup 4 6 8 11)
theorem t110014_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,9,0,5,7,4] [] [] t110014 = true := by
  decide +kernel
def t110013 : CertTree := (.conflictDup 1 3 9 11)
theorem t110013_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,9,0,5,7,4] [] [] t110013 = true := by
  decide +kernel
def t110012 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110012_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,0,5,7,4] [10] [] t110012 = true := by
  decide +kernel
def t110011 : CertTree := (.conflictDup 4 6 7 9)
theorem t110011_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,10,5,7,4] [] [] t110011 = true := by
  decide +kernel
def t110010 : CertTree := (.conflictDup 5 7 8 11)
theorem t110010_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,10,0,5,7,4] [] [] t110010 = true := by
  decide +kernel
def t110009 : CertTree := (.conflictDup 1 3 9 11)
theorem t110009_ok : checkTreeNode 12 85 11 [2,1,10,8,9,6,0,0,5,7,4] [] [] t110009 = true := by
  decide +kernel
def t110008 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110008_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,0,5,7,4] [10] [] t110008 = true := by
  decide +kernel
def t110007 : CertTree := (.conflictDup 4 6 9 11)
theorem t110007_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,7,5,10,4] [] [] t110007 = true := by
  decide +kernel
def t110006 : CertTree := (.conflictDup 3 5 6 8)
theorem t110006_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,10,7,5,0,4] [] [] t110006 = true := by
  decide +kernel
def t110005 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t110005_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,0,7,5,0,4] [] [] t110005 = true := by
  decide +kernel
def t110004 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t110004_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,7,5,0,4] [10] [] t110004 = true := by
  decide +kernel
def t110003 : CertTree := (.conflictDup 4 6 9 11)
theorem t110003_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,7,0,5,10,4] [] [] t110003 = true := by
  decide +kernel
def t110002 : CertTree := (.conflictDup 3 5 6 8)
theorem t110002_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,7,10,5,0,4] [] [] t110002 = true := by
  decide +kernel
def t110001 : CertTree := (.conflictDup 0 3 5 7)
theorem t110001_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,7,0,5,0,4] [] [] t110001 = true := by
  decide +kernel
def t110000 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t110000_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,7,0,5,0,4] [10] [] t110000 = true := by
  decide +kernel
def t109999 : CertTree := (.branch false t149189 [(3,t149190),(7,t149191),(9,t149192)])
theorem t109999_ok : checkTreeNode 12 85 11 [2,1,9,0,8,6,7,0,5,0,4] [] [] t109999 = true := by
  dsimp only [t109999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149189_ok,t149190_ok,t149191_ok,t149192_ok]
  decide +kernel
def t109998 : CertTree := (.conflictDup 4 6 8 10)
theorem t109998_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,7,0,5,10,4] [] [] t109998 = true := by
  decide +kernel
def t109997 : CertTree := (.conflictDup 4 6 7 9)
theorem t109997_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,7,10,5,0,4] [] [] t109997 = true := by
  decide +kernel
def t109996 : CertTree := (.conflictDup 0 3 5 7)
theorem t109996_ok : checkTreeNode 12 85 11 [2,1,10,8,9,6,7,0,5,0,4] [] [] t109996 = true := by
  decide +kernel
def t109995 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109995_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,7,0,5,0,4] [10] [] t109995 = true := by
  decide +kernel
def t109994 : CertTree := (.conflictDup 5 7 9 11)
theorem t109994_ok : checkTreeNode 12 85 11 [2,1,0,9,7,6,8,0,5,10,4] [] [] t109994 = true := by
  decide +kernel
def t109993 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109993_ok : checkTreeNode 12 85 11 [2,1,0,9,7,6,8,10,5,0,4] [] [] t109993 = true := by
  decide +kernel
def t109992 : CertTree := (.conflictDup 0 3 4 6)
theorem t109992_ok : checkTreeNode 12 85 11 [2,1,10,9,7,6,8,0,5,0,4] [] [] t109992 = true := by
  decide +kernel
def t109991 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109991_ok : checkTreeNode 12 85 11 [2,1,0,9,7,6,8,0,5,0,4] [10] [] t109991 = true := by
  decide +kernel
def t109990 : CertTree := (.conflictDup 7 9 9 11)
theorem t109990_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,9,5,10,4] [] [] t109990 = true := by
  decide +kernel
def t109989 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109989_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,10,9,5,0,4] [] [] t109989 = true := by
  decide +kernel
def t109988 : CertTree := (.conflictDup 0 3 4 6)
theorem t109988_ok : checkTreeNode 12 85 11 [2,1,10,8,7,6,0,9,5,0,4] [] [] t109988 = true := by
  decide +kernel
def t109987 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109987_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,9,5,0,4] [10] [] t109987 = true := by
  decide +kernel
def t109986 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t109986_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,10,9,5,8,4] [] [] t109986 = true := by
  decide +kernel
def t109985 : CertTree := (.conflictDup 3 5 8 11)
theorem t109985_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,0,9,5,8,4] [] [] t109985 = true := by
  decide +kernel
def t109984 : CertTree := (.conflictDup 2 4 8 11)
theorem t109984_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,0,9,5,8,4] [] [] t109984 = true := by
  decide +kernel
def t109983 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109983_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,9,5,8,4] [10] [] t109983 = true := by
  decide +kernel
def t109982 : CertTree := (.conflictDup 5 7 7 9)
theorem t109982_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,9,10,5,8,4] [] [] t109982 = true := by
  decide +kernel
def t109981 : CertTree := (.conflictDup 3 5 8 11)
theorem t109981_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,9,0,5,8,4] [] [] t109981 = true := by
  decide +kernel
def t109980 : CertTree := (.conflictDup 2 4 8 11)
theorem t109980_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,9,0,5,8,4] [] [] t109980 = true := by
  decide +kernel
def t109979 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109979_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,9,0,5,8,4] [10] [] t109979 = true := by
  decide +kernel
def t109978 : CertTree := (.conflictDup 4 6 7 9)
theorem t109978_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,10,5,8,4] [] [] t109978 = true := by
  decide +kernel
def t109977 : CertTree := (.conflictDup 3 5 5 7)
theorem t109977_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,10,0,5,8,4] [] [] t109977 = true := by
  decide +kernel
def t109976 : CertTree := (.conflictDup 2 4 8 11)
theorem t109976_ok : checkTreeNode 12 85 11 [2,1,10,7,9,6,0,0,5,8,4] [] [] t109976 = true := by
  decide +kernel
def t109975 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t109975_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,0,5,8,4] [10] [] t109975 = true := by
  decide +kernel
def t109974 : CertTree := (.conflictDup 4 6 8 10)
theorem t109974_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,8,5,10,4] [] [] t109974 = true := by
  decide +kernel
def t109973 : CertTree := (.conflictDup 3 5 5 7)
theorem t109973_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,10,8,5,0,4] [] [] t109973 = true := by
  decide +kernel
def t109972 : CertTree := (.conflictDup 0 3 7 9)
theorem t109972_ok : checkTreeNode 12 85 11 [2,1,10,7,9,6,0,8,5,0,4] [] [] t109972 = true := by
  decide +kernel
def t109971 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109971_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,8,5,0,4] [10] [] t109971 = true := by
  decide +kernel
def t109970 : CertTree := (.conflictDup 5 7 9 11)
theorem t109970_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,8,0,5,10,4] [] [] t109970 = true := by
  decide +kernel
def t109969 : CertTree := (.conflictDup 4 6 7 9)
theorem t109969_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,8,10,5,0,4] [] [] t109969 = true := by
  decide +kernel
def t109968 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t109968_ok : checkTreeNode 12 85 11 [2,1,10,7,9,6,8,0,5,0,4] [] [] t109968 = true := by
  decide +kernel
def t109967 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109967_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,8,0,5,0,4] [10] [] t109967 = true := by
  decide +kernel
def t72290 : CertTree := (.conflictDup 5 7 7 9)
theorem t72290_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,9,5,7,4] [] [] t72290 = true := by
  decide +kernel
def t72289 : CertTree := (.branch false t110032 [(2,t110033),(3,t110034),(7,t110035)])
theorem t72289_ok : checkTreeNode 12 85 10 [2,1,0,0,9,6,8,0,5,7,4] [] [] t72289 = true := by
  dsimp only [t72289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110032_ok,t110033_ok,t110034_ok,t110035_ok]
  decide +kernel
def t72288 : CertTree := (.branch false t110028 [(2,t110029),(4,t110030),(7,t110031)])
theorem t72288_ok : checkTreeNode 12 85 10 [2,1,0,9,0,6,8,0,5,7,4] [] [] t72288 = true := by
  dsimp only [t72288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110028_ok,t110029_ok,t110030_ok,t110031_ok]
  decide +kernel
def t72287 : CertTree := (.conflictDup 0 3 8 10)
theorem t72287_ok : checkTreeNode 12 85 10 [2,1,9,0,0,6,8,0,5,7,4] [] [] t72287 = true := by
  decide +kernel
def t72286 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72286_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,0,5,7,4] [9] [] t72286 = true := by
  decide +kernel
def t72285 : CertTree := (.conflictDup 4 6 7 9)
theorem t72285_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,9,5,7,4] [] [] t72285 = true := by
  decide +kernel
def t72284 : CertTree := (.branch false t110024 [(2,t110025),(3,t110026),(7,t110027)])
theorem t72284_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,9,0,5,7,4] [] [] t72284 = true := by
  dsimp only [t72284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110024_ok,t110025_ok,t110026_ok,t110027_ok]
  decide +kernel
def t72283 : CertTree := (.branch false t110020 [(2,t110021),(6,t110022),(7,t110023)])
theorem t72283_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,0,0,5,7,4] [] [] t72283 = true := by
  dsimp only [t72283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110020_ok,t110021_ok,t110022_ok,t110023_ok]
  decide +kernel
def t72282 : CertTree := (.conflictDup 0 3 8 10)
theorem t72282_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,0,0,5,7,4] [] [] t72282 = true := by
  decide +kernel
def t72281 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72281_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,0,5,7,4] [9] [] t72281 = true := by
  decide +kernel
def t72280 : CertTree := (.branch false t110016 [(2,t110017),(4,t110018),(6,t110019)])
theorem t72280_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,9,5,7,4] [] [] t72280 = true := by
  dsimp only [t72280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110016_ok,t110017_ok,t110018_ok,t110019_ok]
  decide +kernel
def t72279 : CertTree := (.branch false t110012 [(2,t110013),(4,t110014),(7,t110015)])
theorem t72279_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,9,0,5,7,4] [] [] t72279 = true := by
  dsimp only [t72279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110012_ok,t110013_ok,t110014_ok,t110015_ok]
  decide +kernel
def t72278 : CertTree := (.branch false t110008 [(2,t110009),(6,t110010),(7,t110011)])
theorem t72278_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,0,0,5,7,4] [] [] t72278 = true := by
  dsimp only [t72278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110008_ok,t110009_ok,t110010_ok,t110011_ok]
  decide +kernel
def t72277 : CertTree := (.conflictDup 0 3 8 10)
theorem t72277_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,0,0,5,7,4] [] [] t72277 = true := by
  decide +kernel
def t72276 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72276_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,0,5,7,4] [9] [] t72276 = true := by
  decide +kernel
def t72275 : CertTree := (.conflictDup 4 6 8 10)
theorem t72275_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,7,5,9,4] [] [] t72275 = true := by
  decide +kernel
def t72274 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t72274_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,9,7,5,0,4] [] [] t72274 = true := by
  decide +kernel
def t72273 : CertTree := (.branch false t110004 [(2,t110005),(6,t110006),(9,t110007)])
theorem t72273_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,0,7,5,0,4] [] [] t72273 = true := by
  dsimp only [t72273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110004_ok,t110005_ok,t110006_ok,t110007_ok]
  decide +kernel
def t72272 : CertTree := (.conflictDup 0 3 7 9)
theorem t72272_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,0,7,5,0,4] [] [] t72272 = true := by
  decide +kernel
def t72271 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t72271_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,7,5,0,4] [9] [] t72271 = true := by
  decide +kernel
def t72270 : CertTree := (.conflictDup 5 7 9 11)
theorem t72270_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,0,5,9,4] [] [] t72270 = true := by
  decide +kernel
def t72269 : CertTree := (.conflictDup 4 6 7 9)
theorem t72269_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,9,5,0,4] [] [] t72269 = true := by
  decide +kernel
def t72268 : CertTree := (.branch false t110000 [(2,t110001),(7,t110002),(9,t110003)])
theorem t72268_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,7,0,5,0,4] [] [] t72268 = true := by
  dsimp only [t72268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110000_ok,t110001_ok,t110002_ok,t110003_ok]
  decide +kernel
def t72267 : CertTree := (.advance 1 3 t109999)
theorem t72267_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,7,0,5,0,4] [] [] t72267 = true := by
  dsimp only [t72267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109999_ok]
  decide +kernel
def t72266 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72266_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,0,5,0,4] [9] [] t72266 = true := by
  decide +kernel
def t72265 : CertTree := (.conflictDup 5 7 9 11)
theorem t72265_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,0,5,9,4] [] [] t72265 = true := by
  decide +kernel
def t72264 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t72264_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,9,5,0,4] [] [] t72264 = true := by
  decide +kernel
def t72263 : CertTree := (.branch false t109995 [(2,t109996),(7,t109997),(9,t109998)])
theorem t72263_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,7,0,5,0,4] [] [] t72263 = true := by
  dsimp only [t72263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109995_ok,t109996_ok,t109997_ok,t109998_ok]
  decide +kernel
def t72262 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t72262_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,7,0,5,0,4] [] [] t72262 = true := by
  decide +kernel
def t72261 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72261_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,0,5,0,4] [9] [] t72261 = true := by
  decide +kernel
def t72260 : CertTree := (.conflictDup 4 6 9 11)
theorem t72260_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,0,5,9,4] [] [] t72260 = true := by
  decide +kernel
def t72259 : CertTree := (.conflictDup 5 7 7 9)
theorem t72259_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,9,5,0,4] [] [] t72259 = true := by
  decide +kernel
def t72258 : CertTree := (.branch false t109991 [(2,t109992),(7,t109993),(9,t109994)])
theorem t72258_ok : checkTreeNode 12 85 10 [2,1,0,9,7,6,8,0,5,0,4] [] [] t72258 = true := by
  dsimp only [t72258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109991_ok,t109992_ok,t109993_ok,t109994_ok]
  decide +kernel
def t72257 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t72257_ok : checkTreeNode 12 85 10 [2,1,9,0,7,6,8,0,5,0,4] [] [] t72257 = true := by
  decide +kernel
def t72256 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t72256_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,0,5,0,4] [9] [] t72256 = true := by
  decide +kernel
def t72255 : CertTree := (.conflictDup 4 6 9 11)
theorem t72255_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,0,5,9,4] [] [] t72255 = true := by
  decide +kernel
def t72254 : CertTree := (.branch false t109987 [(2,t109988),(6,t109989),(9,t109990)])
theorem t72254_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,9,5,0,4] [] [] t72254 = true := by
  dsimp only [t72254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109987_ok,t109988_ok,t109989_ok,t109990_ok]
  decide +kernel
def t72253 : CertTree := (.conflictDup 3 5 5 7)
theorem t72253_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,9,0,5,0,4] [] [] t72253 = true := by
  decide +kernel
def t72252 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t72252_ok : checkTreeNode 12 85 10 [2,1,9,8,7,6,0,0,5,0,4] [] [] t72252 = true := by
  decide +kernel
def t72251 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72251_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,0,5,0,4] [9] [] t72251 = true := by
  decide +kernel
def t72250 : CertTree := (.branch false t109983 [(2,t109984),(4,t109985),(6,t109986)])
theorem t72250_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,9,5,8,4] [] [] t72250 = true := by
  dsimp only [t72250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109983_ok,t109984_ok,t109985_ok,t109986_ok]
  decide +kernel
def t72249 : CertTree := (.branch false t109979 [(2,t109980),(4,t109981),(7,t109982)])
theorem t72249_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,9,0,5,8,4] [] [] t72249 = true := by
  dsimp only [t72249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109979_ok,t109980_ok,t109981_ok,t109982_ok]
  decide +kernel
def t72248 : CertTree := (.branch false t109975 [(2,t109976),(6,t109977),(7,t109978)])
theorem t72248_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,0,0,5,8,4] [] [] t72248 = true := by
  dsimp only [t72248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109975_ok,t109976_ok,t109977_ok,t109978_ok]
  decide +kernel
def t72247 : CertTree := (.conflictDup 0 3 9 11)
theorem t72247_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,0,0,5,8,4] [] [] t72247 = true := by
  decide +kernel
def t72246 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72246_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,0,5,8,4] [9] [] t72246 = true := by
  decide +kernel
def t72245 : CertTree := (.conflictDup 7 9 9 11)
theorem t72245_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,8,5,9,4] [] [] t72245 = true := by
  decide +kernel
def t72244 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t72244_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,9,8,5,0,4] [] [] t72244 = true := by
  decide +kernel
def t72243 : CertTree := (.branch false t109971 [(2,t109972),(6,t109973),(9,t109974)])
theorem t72243_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,0,8,5,0,4] [] [] t72243 = true := by
  dsimp only [t72243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109971_ok,t109972_ok,t109973_ok,t109974_ok]
  decide +kernel
def t72242 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t72242_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,0,8,5,0,4] [] [] t72242 = true := by
  decide +kernel
def t72241 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t72241_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,8,5,0,4] [9] [] t72241 = true := by
  decide +kernel
def t72240 : CertTree := (.conflictDup 5 7 8 10)
theorem t72240_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,0,5,9,4] [] [] t72240 = true := by
  decide +kernel
def t72239 : CertTree := (.conflictDup 5 7 7 9)
theorem t72239_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,9,5,0,4] [] [] t72239 = true := by
  decide +kernel
def t72238 : CertTree := (.branch false t109967 [(2,t109968),(7,t109969),(9,t109970)])
theorem t72238_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,8,0,5,0,4] [] [] t72238 = true := by
  dsimp only [t72238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109967_ok,t109968_ok,t109969_ok,t109970_ok]
  decide +kernel
def t72237 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t72237_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,8,0,5,0,4] [] [] t72237 = true := by
  decide +kernel
def t72236 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t72236_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,0,5,0,4] [9] [] t72236 = true := by
  decide +kernel
def t72235 : CertTree := (.conflictDup 4 6 8 10)
theorem t72235_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,0,5,9,4] [] [] t72235 = true := by
  decide +kernel
def t72234 : CertTree := (.conflictDup 4 6 7 9)
theorem t72234_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,9,5,0,4] [] [] t72234 = true := by
  decide +kernel
def t72233 : CertTree := (.conflictDup 3 5 5 7)
theorem t72233_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,9,0,5,0,4] [] [] t72233 = true := by
  decide +kernel
def t72232 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t72232_ok : checkTreeNode 12 85 10 [2,1,9,7,8,6,0,0,5,0,4] [] [] t72232 = true := by
  decide +kernel
def t72231 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t72231_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,0,5,0,4] [9] [] t72231 = true := by
  decide +kernel
def t38781 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t38781_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,8,5,7,4] [] [] t38781 = true := by
  decide +kernel
def t38780 : CertTree := (.branch false t72286 [(2,t72287),(3,t72288),(4,t72289),(7,t72290)])
theorem t38780_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,0,5,7,4] [] [] t38780 = true := by
  dsimp only [t38780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72286_ok,t72287_ok,t72288_ok,t72289_ok,t72290_ok]
  decide +kernel
def t38779 : CertTree := (.branch false t72281 [(2,t72282),(3,t72283),(6,t72284),(7,t72285)])
theorem t38779_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,0,5,7,4] [] [] t38779 = true := by
  dsimp only [t38779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72281_ok,t72282_ok,t72283_ok,t72284_ok,t72285_ok]
  decide +kernel
def t38778 : CertTree := (.branch false t72276 [(2,t72277),(4,t72278),(6,t72279),(7,t72280)])
theorem t38778_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,0,5,7,4] [] [] t38778 = true := by
  dsimp only [t38778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72276_ok,t72277_ok,t72278_ok,t72279_ok,t72280_ok]
  decide +kernel
def t38777 : CertTree := (.conflictDup 0 3 9 11)
theorem t38777_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,0,5,7,4] [] [] t38777 = true := by
  decide +kernel
def t38776 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t38776_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,0,5,7,4] [8] [] t38776 = true := by
  decide +kernel
def t38775 : CertTree := (.conflictDup 7 9 9 11)
theorem t38775_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,7,5,8,4] [] [] t38775 = true := by
  decide +kernel
def t38774 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38774_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,7,5,0,4] [] [] t38774 = true := by
  decide +kernel
def t38773 : CertTree := (.branch false t72271 [(2,t72272),(3,t72273),(6,t72274),(9,t72275)])
theorem t38773_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,7,5,0,4] [] [] t38773 = true := by
  dsimp only [t38773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72271_ok,t72272_ok,t72273_ok,t72274_ok,t72275_ok]
  decide +kernel
def t38772 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t38772_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,7,5,0,4] [] [] t38772 = true := by
  decide +kernel
def t38771 : CertTree := (.dual 10003 [(1053,p 0x172d4916a41324e61e68a41852082102),(526,p 0xb94a4911ce61a2108),(526,p 0x5a941ce71a2108),(527,p 0x5a941ce7162108)] [])
theorem t38771_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,7,5,0,4] [] [] t38771 = true := by
  decide +kernel
def t38770 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t38770_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,7,5,0,4] [8] [] t38770 = true := by
  decide +kernel
def t38769 : CertTree := (.conflictDup 5 7 8 10)
theorem t38769_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,5,8,4] [] [] t38769 = true := by
  decide +kernel
def t38768 : CertTree := (.conflictDup 5 7 7 9)
theorem t38768_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,8,5,0,4] [] [] t38768 = true := by
  decide +kernel
def t38767 : CertTree := (.branch false t72266 [(2,t72267),(3,t72268),(7,t72269),(9,t72270)])
theorem t38767_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,7,0,5,0,4] [] [] t38767 = true := by
  dsimp only [t38767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72266_ok,t72267_ok,t72268_ok,t72269_ok,t72270_ok]
  decide +kernel
def t38766 : CertTree := (.branch false t72261 [(2,t72262),(4,t72263),(7,t72264),(9,t72265)])
theorem t38766_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,7,0,5,0,4] [] [] t38766 = true := by
  dsimp only [t38766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72261_ok,t72262_ok,t72263_ok,t72264_ok,t72265_ok]
  decide +kernel
def t38765 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t38765_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,7,0,5,0,4] [] [] t38765 = true := by
  decide +kernel
def t38764 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t38764_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,5,0,4] [8] [] t38764 = true := by
  decide +kernel
def t38763 : CertTree := (.conflictDup 4 6 8 10)
theorem t38763_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,5,8,4] [] [] t38763 = true := by
  decide +kernel
def t38762 : CertTree := (.conflictDup 4 6 7 9)
theorem t38762_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,8,5,0,4] [] [] t38762 = true := by
  decide +kernel
def t38761 : CertTree := (.branch false t72256 [(2,t72257),(3,t72258),(7,t72259),(9,t72260)])
theorem t38761_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,8,0,5,0,4] [] [] t38761 = true := by
  dsimp only [t38761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72256_ok,t72257_ok,t72258_ok,t72259_ok,t72260_ok]
  decide +kernel
def t38760 : CertTree := (.branch false t72251 [(2,t72252),(6,t72253),(7,t72254),(9,t72255)])
theorem t38760_ok : checkTreeNode 12 85 9 [2,1,0,8,7,6,0,0,5,0,4] [] [] t38760 = true := by
  dsimp only [t38760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72251_ok,t72252_ok,t72253_ok,t72254_ok,t72255_ok]
  decide +kernel
def t38759 : CertTree := (.dual 10001 [(370,p 0x172d492ea92730939478c41862083102),(371,p 0x172d492a990730739468a41852082902),(1852,p 0xb94a4933c73982108)] [])
theorem t38759_ok : checkTreeNode 12 85 9 [2,1,8,0,7,6,0,0,5,0,4] [] [] t38759 = true := by
  decide +kernel
def t38758 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t38758_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,5,0,4] [8] [] t38758 = true := by
  decide +kernel
def t38757 : CertTree := (.branch false t72246 [(2,t72247),(4,t72248),(6,t72249),(7,t72250)])
theorem t38757_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,5,8,4] [] [] t38757 = true := by
  dsimp only [t38757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72246_ok,t72247_ok,t72248_ok,t72249_ok,t72250_ok]
  decide +kernel
def t38756 : CertTree := (.branch false t72241 [(2,t72242),(4,t72243),(6,t72244),(9,t72245)])
theorem t38756_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,8,5,0,4] [] [] t38756 = true := by
  dsimp only [t38756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72241_ok,t72242_ok,t72243_ok,t72244_ok,t72245_ok]
  decide +kernel
def t38755 : CertTree := (.branch false t72236 [(2,t72237),(4,t72238),(7,t72239),(9,t72240)])
theorem t38755_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,8,0,5,0,4] [] [] t38755 = true := by
  dsimp only [t38755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72236_ok,t72237_ok,t72238_ok,t72239_ok,t72240_ok]
  decide +kernel
def t38754 : CertTree := (.branch false t72231 [(2,t72232),(6,t72233),(7,t72234),(9,t72235)])
theorem t38754_ok : checkTreeNode 12 85 9 [2,1,0,7,8,6,0,0,5,0,4] [] [] t38754 = true := by
  dsimp only [t38754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72231_ok,t72232_ok,t72233_ok,t72234_ok,t72235_ok]
  decide +kernel
def t38753 : CertTree := (.dual 10000 [(64,p 0x172d492e990730f18a40c51852882942),(1019,p 0x5cb524ba641cc3c62902946),(63,p 0x5cb5249a641cc3c62902946),(128,p 0x2e5a924d120e61e2948),(382,p 0x2e5a924511ce61a2948),(382,p 0x5a9444739c314a),(64,p 0x529444739c314a),(382,p 0x529444739c294a)] [])
theorem t38753_ok : checkTreeNode 12 85 9 [2,1,8,7,0,6,0,0,5,0,4] [] [] t38753 = true := by
  decide +kernel
def t38752 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t38752_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,5,0,4] [8] [] t38752 = true := by
  decide +kernel
def t19273 : CertTree := (.branch false t38776 [(2,t38777),(3,t38778),(4,t38779),(6,t38780),(7,t38781)])
theorem t19273_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,5,7,4] [] [] t19273 = true := by
  dsimp only [t19273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38776_ok,t38777_ok,t38778_ok,t38779_ok,t38780_ok,t38781_ok]
  decide +kernel
def t19272 : CertTree := (.branch false t38770 [(2,t38771),(3,t38772),(4,t38773),(6,t38774),(9,t38775)])
theorem t19272_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,7,5,0,4] [] [] t19272 = true := by
  dsimp only [t19272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38770_ok,t38771_ok,t38772_ok,t38773_ok,t38774_ok,t38775_ok]
  decide +kernel
def t19271 : CertTree := (.branch false t38764 [(2,t38765),(3,t38766),(4,t38767),(7,t38768),(9,t38769)])
theorem t19271_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,7,0,5,0,4] [] [] t19271 = true := by
  dsimp only [t19271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38764_ok,t38765_ok,t38766_ok,t38767_ok,t38768_ok,t38769_ok]
  decide +kernel
def t19270 : CertTree := (.branch false t38758 [(2,t38759),(3,t38760),(6,t38761),(7,t38762),(9,t38763)])
theorem t19270_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,0,0,5,0,4] [] [] t19270 = true := by
  dsimp only [t19270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38758_ok,t38759_ok,t38760_ok,t38761_ok,t38762_ok,t38763_ok]
  decide +kernel
def t19269 : CertTree := (.branch false t38752 [(2,t38753),(4,t38754),(6,t38755),(7,t38756),(9,t38757)])
theorem t19269_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,0,0,5,0,4] [] [] t19269 = true := by
  dsimp only [t19269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38752_ok,t38753_ok,t38754_ok,t38755_ok,t38756_ok,t38757_ok]
  decide +kernel
def t19268 : CertTree := (.dual 9999 [(236,p 0x2e5a925d324e62268c41862082902),(236,p 0x2e5a925d324e61e68a41852082902),(473,p 0x2e5a924d320e61e58841842082102),(315,p 0x2e5a924d11ce61a58841842082102),(1338,p 0x2e52924cf1ce61a2108)] [])
theorem t19268_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,0,0,5,0,4] [] [] t19268 = true := by
  decide +kernel
def t19267 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t19267_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,5,0,4] [7] [] t19267 = true := by
  decide +kernel
def t8888 : CertTree := (.branch false t19267 [(2,t19268),(3,t19269),(4,t19270),(6,t19271),(7,t19272),(9,t19273)])
theorem t8888_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,0,0,5,0,4] [] [] t8888 = true := by
  dsimp only [t8888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19267_ok,t19268_ok,t19269_ok,t19270_ok,t19271_ok,t19272_ok,t19273_ok]
  decide +kernel
end Pure12L85
