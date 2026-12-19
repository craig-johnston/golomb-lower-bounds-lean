import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186980 : CertTree := (.conflictDup 6 8 8 10)
theorem t186980_ok : checkTreeNode 12 85 14 [1,2,8,0,5,9,7,12,6,13,4] [] [] t186980 = true := by
  decide +kernel
def t186979 : CertTree := (.conflictDup 3 5 7 9)
theorem t186979_ok : checkTreeNode 12 85 14 [1,2,8,13,5,9,7,12,6,0,4] [] [] t186979 = true := by
  decide +kernel
def t186978 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t186978_ok : checkTreeNode 12 85 14 [1,2,8,0,5,9,7,12,6,0,4] [13] [] t186978 = true := by
  decide +kernel
def t158821 : CertTree := (.conflictDup 4 6 8 11)
theorem t158821_ok : checkTreeNode 12 85 13 [1,2,0,9,5,12,8,10,6,7,4] [] [] t158821 = true := by
  decide +kernel
def t158820 : CertTree := (.conflictDup 1 4 7 10)
theorem t158820_ok : checkTreeNode 12 85 13 [1,2,12,9,5,0,8,10,6,7,4] [] [] t158820 = true := by
  decide +kernel
def t158819 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158819_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,8,10,6,7,4] [12] [] t158819 = true := by
  decide +kernel
def t158818 : CertTree := (.conflictDup 5 7 7 9)
theorem t158818_ok : checkTreeNode 12 85 13 [1,2,0,9,5,10,8,12,6,7,4] [] [] t158818 = true := by
  decide +kernel
def t158817 : CertTree := (.conflictDup 1 4 4 7)
theorem t158817_ok : checkTreeNode 12 85 13 [1,2,12,9,5,10,8,0,6,7,4] [] [] t158817 = true := by
  decide +kernel
def t158816 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158816_ok : checkTreeNode 12 85 13 [1,2,0,9,5,10,8,0,6,7,4] [12] [] t158816 = true := by
  decide +kernel
def t158815 : CertTree := (.conflictDup 6 8 8 11)
theorem t158815_ok : checkTreeNode 12 85 13 [1,2,8,0,5,0,7,12,6,9,4] [] [] t158815 = true := by
  decide +kernel
def t158814 : CertTree := (.conflictDup 5 7 8 11)
theorem t158814_ok : checkTreeNode 12 85 13 [1,2,8,0,5,12,7,0,6,9,4] [] [] t158814 = true := by
  decide +kernel
def t158813 : CertTree := (.dual 20 [(1,p 0x5ca41c89062873103186),(1,p 0x2e4a0e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t158813_ok : checkTreeNode 12 85 13 [1,2,8,12,5,0,7,0,6,9,4] [] [] t158813 = true := by
  decide +kernel
def t158812 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t158812_ok : checkTreeNode 12 85 13 [1,2,8,0,5,0,7,0,6,9,4] [12] [] t158812 = true := by
  decide +kernel
def t158811 : CertTree := (.conflictDup 5 7 9 11)
theorem t158811_ok : checkTreeNode 12 85 13 [1,2,8,0,5,9,7,0,6,12,4] [] [] t158811 = true := by
  decide +kernel
def t158810 : CertTree := (.branch false t186978 [(3,t186979),(9,t186980)])
theorem t158810_ok : checkTreeNode 12 85 13 [1,2,8,0,5,9,7,12,6,0,4] [] [] t158810 = true := by
  dsimp only [t158810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186978_ok,t186979_ok,t186980_ok]
  decide +kernel
def t158809 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t158809_ok : checkTreeNode 12 85 13 [1,2,8,12,5,9,7,0,6,0,4] [] [] t158809 = true := by
  decide +kernel
def t158808 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t158808_ok : checkTreeNode 12 85 13 [1,2,8,0,5,9,7,0,6,0,4] [12] [] t158808 = true := by
  decide +kernel
def t119593 : CertTree := (.branch false t158819 [(2,t158820),(5,t158821)])
theorem t119593_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,8,10,6,7,4] [] [] t119593 = true := by
  dsimp only [t119593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158819_ok,t158820_ok,t158821_ok]
  decide +kernel
def t119592 : CertTree := (.branch false t158816 [(2,t158817),(7,t158818)])
theorem t119592_ok : checkTreeNode 12 85 12 [1,2,0,9,5,10,8,0,6,7,4] [] [] t119592 = true := by
  dsimp only [t119592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158816_ok,t158817_ok,t158818_ok]
  decide +kernel
def t119591 : CertTree := (.branch false t158812 [(3,t158813),(5,t158814),(7,t158815)])
theorem t119591_ok : checkTreeNode 12 85 12 [1,2,8,0,5,0,7,0,6,9,4] [] [] t119591 = true := by
  dsimp only [t119591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158812_ok,t158813_ok,t158814_ok,t158815_ok]
  decide +kernel
def t119590 : CertTree := (.branch false t158808 [(3,t158809),(7,t158810),(9,t158811)])
theorem t119590_ok : checkTreeNode 12 85 12 [1,2,8,0,5,9,7,0,6,0,4] [] [] t119590 = true := by
  dsimp only [t119590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158808_ok,t158809_ok,t158810_ok,t158811_ok]
  decide +kernel
def t81987 : CertTree := (.advance 9 11 t119593)
theorem t81987_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,8,10,6,7,4] [] [] t81987 = true := by
  dsimp only [t81987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119593_ok]
  decide +kernel
def t81986 : CertTree := (.advance 9 11 t119592)
theorem t81986_ok : checkTreeNode 12 85 11 [1,2,0,9,5,10,8,0,6,7,4] [] [] t81986 = true := by
  dsimp only [t81986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119592_ok]
  decide +kernel
def t81985 : CertTree := (.conflictDup 0 3 8 10)
theorem t81985_ok : checkTreeNode 12 85 11 [1,2,10,9,5,0,8,0,6,7,4] [] [] t81985 = true := by
  decide +kernel
def t81984 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81984_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,8,0,6,7,4] [10] [] t81984 = true := by
  decide +kernel
def t81983 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t81983_ok : checkTreeNode 12 85 11 [1,2,0,0,5,10,9,7,6,8,4] [] [] t81983 = true := by
  decide +kernel
def t81982 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81982_ok : checkTreeNode 12 85 11 [1,2,0,10,5,0,9,7,6,8,4] [] [] t81982 = true := by
  decide +kernel
def t81981 : CertTree := (.conflictDup 1 3 9 11)
theorem t81981_ok : checkTreeNode 12 85 11 [1,2,10,0,5,0,9,7,6,8,4] [] [] t81981 = true := by
  decide +kernel
def t81980 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81980_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,9,7,6,8,4] [10] [] t81980 = true := by
  decide +kernel
def t81979 : CertTree := (.conflictDup 4 6 7 9)
theorem t81979_ok : checkTreeNode 12 85 11 [1,2,0,0,5,10,7,9,6,8,4] [] [] t81979 = true := by
  decide +kernel
def t81978 : CertTree := (.conflictDup 3 5 7 9)
theorem t81978_ok : checkTreeNode 12 85 11 [1,2,0,10,5,0,7,9,6,8,4] [] [] t81978 = true := by
  decide +kernel
def t81977 : CertTree := (.conflictDup 1 3 9 11)
theorem t81977_ok : checkTreeNode 12 85 11 [1,2,10,0,5,0,7,9,6,8,4] [] [] t81977 = true := by
  decide +kernel
def t81976 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81976_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,7,9,6,8,4] [10] [] t81976 = true := by
  decide +kernel
def t81975 : CertTree := (.conflictDup 3 5 9 11)
theorem t81975_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,7,0,6,10,4] [] [] t81975 = true := by
  decide +kernel
def t81974 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t81974_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,7,10,6,0,4] [] [] t81974 = true := by
  decide +kernel
def t81973 : CertTree := (.conflictDup 0 3 4 6)
theorem t81973_ok : checkTreeNode 12 85 11 [1,2,10,9,5,8,7,0,6,0,4] [] [] t81973 = true := by
  decide +kernel
def t81972 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81972_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,7,0,6,0,4] [10] [] t81972 = true := by
  decide +kernel
def t81971 : CertTree := (.conflictDup 4 7 8 11)
theorem t81971_ok : checkTreeNode 12 85 11 [1,2,9,0,5,8,7,0,6,10,4] [] [] t81971 = true := by
  decide +kernel
def t81970 : CertTree := (.dual 10002 [(654,p 0x172d4916a40b51c78c41852082902),(94,p 0x172d4916a40b51c78a41852082902),(934,p 0x5cb5242908),(94,p 0x2e5292)] [])
theorem t81970_ok : checkTreeNode 12 85 11 [1,2,9,0,5,8,7,10,6,0,4] [] [] t81970 = true := by
  decide +kernel
def t81969 : CertTree := (.conflictDup 3 5 5 7)
theorem t81969_ok : checkTreeNode 12 85 11 [1,2,9,10,5,8,7,0,6,0,4] [] [] t81969 = true := by
  decide +kernel
def t81968 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t81968_ok : checkTreeNode 12 85 11 [1,2,9,0,5,8,7,0,6,0,4] [10] [] t81968 = true := by
  decide +kernel
def t81967 : CertTree := (.conflictDup 4 6 9 11)
theorem t81967_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,7,0,6,10,4] [] [] t81967 = true := by
  decide +kernel
def t81966 : CertTree := (.conflictDup 5 7 7 9)
theorem t81966_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,7,10,6,0,4] [] [] t81966 = true := by
  decide +kernel
def t81965 : CertTree := (.conflictDup 0 4 4 7)
theorem t81965_ok : checkTreeNode 12 85 11 [1,2,10,8,5,9,7,0,6,0,4] [] [] t81965 = true := by
  decide +kernel
def t81964 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81964_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,7,0,6,0,4] [10] [] t81964 = true := by
  decide +kernel
def t81963 : CertTree := (.advance 0 3 t119591)
theorem t81963_ok : checkTreeNode 12 85 11 [1,2,8,0,5,0,7,0,6,9,4] [] [] t81963 = true := by
  dsimp only [t81963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119591_ok]
  decide +kernel
def t81962 : CertTree := (.advance 0 3 t119590)
theorem t81962_ok : checkTreeNode 12 85 11 [1,2,8,0,5,9,7,0,6,0,4] [] [] t81962 = true := by
  dsimp only [t81962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119590_ok]
  decide +kernel
def t81961 : CertTree := (.dual 4 [(1,p 0xd24318818c2)] [])
theorem t81961_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,10,8,6,9,4] [] [] t81961 = true := by
  decide +kernel
def t81960 : CertTree := (.conflictDup 3 5 8 10)
theorem t81960_ok : checkTreeNode 12 85 11 [1,2,0,10,5,7,0,8,6,9,4] [] [] t81960 = true := by
  decide +kernel
def t81959 : CertTree := (.conflictDup 0 3 9 11)
theorem t81959_ok : checkTreeNode 12 85 11 [1,2,10,0,5,7,0,8,6,9,4] [] [] t81959 = true := by
  decide +kernel
def t81958 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81958_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,0,8,6,9,4] [10] [] t81958 = true := by
  decide +kernel
def t81957 : CertTree := (.conflictDup 3 5 9 11)
theorem t81957_ok : checkTreeNode 12 85 11 [1,2,0,9,5,7,8,0,6,10,4] [] [] t81957 = true := by
  decide +kernel
def t81956 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t81956_ok : checkTreeNode 12 85 11 [1,2,0,9,5,7,8,10,6,0,4] [] [] t81956 = true := by
  decide +kernel
def t81955 : CertTree := (.conflictDup 1 3 4 6)
theorem t81955_ok : checkTreeNode 12 85 11 [1,2,10,9,5,7,8,0,6,0,4] [] [] t81955 = true := by
  decide +kernel
def t81954 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81954_ok : checkTreeNode 12 85 11 [1,2,0,9,5,7,8,0,6,0,4] [10] [] t81954 = true := by
  decide +kernel
def t81953 : CertTree := (.conflictDup 3 6 8 11)
theorem t81953_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,0,9,6,10,4] [] [] t81953 = true := by
  decide +kernel
def t81952 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t81952_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,10,9,6,0,4] [] [] t81952 = true := by
  decide +kernel
def t81951 : CertTree := (.conflictDup 1 3 4 6)
theorem t81951_ok : checkTreeNode 12 85 11 [1,2,10,8,5,7,0,9,6,0,4] [] [] t81951 = true := by
  decide +kernel
def t81950 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81950_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,0,9,6,0,4] [10] [] t81950 = true := by
  decide +kernel
def t81949 : CertTree := (.conflictDup 3 6 8 11)
theorem t81949_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,9,0,6,10,4] [] [] t81949 = true := by
  decide +kernel
def t81948 : CertTree := (.conflictDup 5 7 7 9)
theorem t81948_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,9,10,6,0,4] [] [] t81948 = true := by
  decide +kernel
def t81947 : CertTree := (.conflictDup 0 4 4 7)
theorem t81947_ok : checkTreeNode 12 85 11 [1,2,10,8,5,7,9,0,6,0,4] [] [] t81947 = true := by
  decide +kernel
def t81946 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81946_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,9,0,6,0,4] [10] [] t81946 = true := by
  decide +kernel
def t81945 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81945_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,10,8,6,9,4] [] [] t81945 = true := by
  decide +kernel
def t81944 : CertTree := (.conflictDup 4 6 8 10)
theorem t81944_ok : checkTreeNode 12 85 11 [1,2,0,7,5,10,0,8,6,9,4] [] [] t81944 = true := by
  decide +kernel
def t81943 : CertTree := (.conflictDup 0 3 9 11)
theorem t81943_ok : checkTreeNode 12 85 11 [1,2,10,7,5,0,0,8,6,9,4] [] [] t81943 = true := by
  decide +kernel
def t81942 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81942_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,0,8,6,9,4] [10] [] t81942 = true := by
  decide +kernel
def t81941 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81941_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,8,10,6,9,4] [] [] t81941 = true := by
  decide +kernel
def t81940 : CertTree := (.conflictDup 4 6 8 10)
theorem t81940_ok : checkTreeNode 12 85 11 [1,2,0,7,5,10,8,0,6,9,4] [] [] t81940 = true := by
  decide +kernel
def t81939 : CertTree := (.conflictDup 0 3 9 11)
theorem t81939_ok : checkTreeNode 12 85 11 [1,2,10,7,5,0,8,0,6,9,4] [] [] t81939 = true := by
  decide +kernel
def t81938 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81938_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,8,0,6,9,4] [10] [] t81938 = true := by
  decide +kernel
def t81937 : CertTree := (.conflictDup 4 6 9 11)
theorem t81937_ok : checkTreeNode 12 85 11 [1,2,0,7,5,9,8,0,6,10,4] [] [] t81937 = true := by
  decide +kernel
def t81936 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t81936_ok : checkTreeNode 12 85 11 [1,2,0,7,5,9,8,10,6,0,4] [] [] t81936 = true := by
  decide +kernel
def t81935 : CertTree := (.conflictDup 2 4 5 7)
theorem t81935_ok : checkTreeNode 12 85 11 [1,2,10,7,5,9,8,0,6,0,4] [] [] t81935 = true := by
  decide +kernel
def t81934 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81934_ok : checkTreeNode 12 85 11 [1,2,0,7,5,9,8,0,6,0,4] [10] [] t81934 = true := by
  decide +kernel
def t81933 : CertTree := (.conflictDup 3 6 8 11)
theorem t81933_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,0,9,6,10,4] [] [] t81933 = true := by
  decide +kernel
def t81932 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t81932_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,10,9,6,0,4] [] [] t81932 = true := by
  decide +kernel
def t81931 : CertTree := (.conflictDup 0 3 4 6)
theorem t81931_ok : checkTreeNode 12 85 11 [1,2,10,7,5,8,0,9,6,0,4] [] [] t81931 = true := by
  decide +kernel
def t81930 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81930_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,0,9,6,0,4] [10] [] t81930 = true := by
  decide +kernel
def t81929 : CertTree := (.conflictDup 3 6 8 11)
theorem t81929_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,9,0,6,10,4] [] [] t81929 = true := by
  decide +kernel
def t81928 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t81928_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,9,10,6,0,4] [] [] t81928 = true := by
  decide +kernel
def t81927 : CertTree := (.conflictDup 2 4 5 7)
theorem t81927_ok : checkTreeNode 12 85 11 [1,2,10,7,5,8,9,0,6,0,4] [] [] t81927 = true := by
  decide +kernel
def t81926 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81926_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,9,0,6,0,4] [10] [] t81926 = true := by
  decide +kernel
def t46158 : CertTree := (.conflictDup 6 8 8 11)
theorem t46158_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,9,8,6,7,4] [] [] t46158 = true := by
  decide +kernel
def t46157 : CertTree := (.conflictDup 4 6 7 9)
theorem t46157_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,0,8,6,7,4] [] [] t46157 = true := by
  decide +kernel
def t46156 : CertTree := (.conflictDup 3 5 7 9)
theorem t46156_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,0,8,6,7,4] [] [] t46156 = true := by
  decide +kernel
def t46155 : CertTree := (.conflictDup 1 3 9 11)
theorem t46155_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,0,8,6,7,4] [] [] t46155 = true := by
  decide +kernel
def t46154 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t46154_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,0,8,6,7,4] [9] [] t46154 = true := by
  decide +kernel
def t46153 : CertTree := (.conflictDup 6 8 8 11)
theorem t46153_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,9,6,7,4] [] [] t46153 = true := by
  decide +kernel
def t46152 : CertTree := (.conflictDup 5 7 8 11)
theorem t46152_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,0,6,7,4] [] [] t46152 = true := by
  decide +kernel
def t46151 : CertTree := (.branch false t81984 [(2,t81985),(5,t81986),(7,t81987)])
theorem t46151_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,0,6,7,4] [] [] t46151 = true := by
  dsimp only [t46151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81984_ok,t81985_ok,t81986_ok,t81987_ok]
  decide +kernel
def t46150 : CertTree := (.conflictDup 1 3 9 11)
theorem t46150_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,0,6,7,4] [] [] t46150 = true := by
  decide +kernel
def t46149 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46149_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,0,6,7,4] [9] [] t46149 = true := by
  decide +kernel
def t46148 : CertTree := (.branch false t81980 [(2,t81981),(3,t81982),(5,t81983)])
theorem t46148_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,9,7,6,8,4] [] [] t46148 = true := by
  dsimp only [t46148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81980_ok,t81981_ok,t81982_ok,t81983_ok]
  decide +kernel
def t46147 : CertTree := (.conflictDup 4 6 8 10)
theorem t46147_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,0,7,6,8,4] [] [] t46147 = true := by
  decide +kernel
def t46146 : CertTree := (.conflictDup 3 5 8 10)
theorem t46146_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,0,7,6,8,4] [] [] t46146 = true := by
  decide +kernel
def t46145 : CertTree := (.conflictDup 0 3 9 11)
theorem t46145_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,0,7,6,8,4] [] [] t46145 = true := by
  decide +kernel
def t46144 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t46144_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,0,7,6,8,4] [9] [] t46144 = true := by
  decide +kernel
def t46143 : CertTree := (.branch false t81976 [(2,t81977),(3,t81978),(5,t81979)])
theorem t46143_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,9,6,8,4] [] [] t46143 = true := by
  dsimp only [t46143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81976_ok,t81977_ok,t81978_ok,t81979_ok]
  decide +kernel
def t46142 : CertTree := (.conflictDup 4 6 8 10)
theorem t46142_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,7,0,6,8,4] [] [] t46142 = true := by
  decide +kernel
def t46141 : CertTree := (.conflictDup 3 5 8 10)
theorem t46141_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,7,0,6,8,4] [] [] t46141 = true := by
  decide +kernel
def t46140 : CertTree := (.conflictDup 0 3 9 11)
theorem t46140_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,7,0,6,8,4] [] [] t46140 = true := by
  decide +kernel
def t46139 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46139_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,0,6,8,4] [9] [] t46139 = true := by
  decide +kernel
def t46138 : CertTree := (.conflictDup 4 6 9 11)
theorem t46138_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,0,6,9,4] [] [] t46138 = true := by
  decide +kernel
def t46137 : CertTree := (.conflictDup 5 7 7 9)
theorem t46137_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,9,6,0,4] [] [] t46137 = true := by
  decide +kernel
def t46136 : CertTree := (.branch false t81972 [(2,t81973),(7,t81974),(9,t81975)])
theorem t46136_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,7,0,6,0,4] [] [] t46136 = true := by
  dsimp only [t46136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81972_ok,t81973_ok,t81974_ok,t81975_ok]
  decide +kernel
def t46135 : CertTree := (.branch false t81968 [(3,t81969),(7,t81970),(9,t81971)])
theorem t46135_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,7,0,6,0,4] [] [] t46135 = true := by
  dsimp only [t46135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81968_ok,t81969_ok,t81970_ok,t81971_ok]
  decide +kernel
def t46134 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46134_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,0,6,0,4] [9] [] t46134 = true := by
  decide +kernel
def t46133 : CertTree := (.conflictDup 3 5 9 11)
theorem t46133_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,0,6,9,4] [] [] t46133 = true := by
  decide +kernel
def t46132 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t46132_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,9,6,0,4] [] [] t46132 = true := by
  decide +kernel
def t46131 : CertTree := (.branch false t81964 [(2,t81965),(7,t81966),(9,t81967)])
theorem t46131_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,7,0,6,0,4] [] [] t46131 = true := by
  dsimp only [t46131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81964_ok,t81965_ok,t81966_ok,t81967_ok]
  decide +kernel
def t46130 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46130_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,7,0,6,0,4] [] [] t46130 = true := by
  decide +kernel
def t46129 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46129_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,0,6,0,4] [9] [] t46129 = true := by
  decide +kernel
def t46128 : CertTree := (.advance 1 3 t81963)
theorem t46128_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,7,0,6,9,4] [] [] t46128 = true := by
  dsimp only [t46128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81963_ok]
  decide +kernel
def t46127 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t46127_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,7,9,6,0,4] [] [] t46127 = true := by
  decide +kernel
def t46126 : CertTree := (.advance 1 3 t81962)
theorem t46126_ok : checkTreeNode 12 85 10 [1,2,8,0,5,9,7,0,6,0,4] [] [] t46126 = true := by
  dsimp only [t46126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81962_ok]
  decide +kernel
def t46125 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46125_ok : checkTreeNode 12 85 10 [1,2,8,9,5,0,7,0,6,0,4] [] [] t46125 = true := by
  decide +kernel
def t46124 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t46124_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,7,0,6,0,4] [9] [] t46124 = true := by
  decide +kernel
def t46123 : CertTree := (.branch false t81958 [(2,t81959),(3,t81960),(6,t81961)])
theorem t46123_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,8,6,9,4] [] [] t46123 = true := by
  dsimp only [t46123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81958_ok,t81959_ok,t81960_ok,t81961_ok]
  decide +kernel
def t46122 : CertTree := (.dual 25 [(1,p 0x5cb5245a902d4714a30f34518828c2),(1,p 0x2e5a922d4816a38f2c518828c2),(2,p 0xb96a48b1c318818c2)] [])
theorem t46122_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,9,8,6,0,4] [] [] t46122 = true := by
  decide +kernel
def t46121 : CertTree := (.conflictDup 3 5 7 9)
theorem t46121_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,0,8,6,0,4] [] [] t46121 = true := by
  decide +kernel
def t46120 : CertTree := (.conflictDup 0 3 4 6)
theorem t46120_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,0,8,6,0,4] [] [] t46120 = true := by
  decide +kernel
def t46119 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t46119_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,8,6,0,4] [9] [] t46119 = true := by
  decide +kernel
def t46118 : CertTree := (.conflictDup 5 7 8 10)
theorem t46118_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,0,6,9,4] [] [] t46118 = true := by
  decide +kernel
def t46117 : CertTree := (.conflictDup 5 7 7 9)
theorem t46117_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,9,6,0,4] [] [] t46117 = true := by
  decide +kernel
def t46116 : CertTree := (.branch false t81954 [(2,t81955),(7,t81956),(9,t81957)])
theorem t46116_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,8,0,6,0,4] [] [] t46116 = true := by
  dsimp only [t46116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81954_ok,t81955_ok,t81956_ok,t81957_ok]
  decide +kernel
def t46115 : CertTree := (.conflictDup 0 3 4 6)
theorem t46115_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,8,0,6,0,4] [] [] t46115 = true := by
  decide +kernel
def t46114 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46114_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,0,6,0,4] [9] [] t46114 = true := by
  decide +kernel
def t46113 : CertTree := (.conflictDup 3 5 9 11)
theorem t46113_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,0,6,9,4] [] [] t46113 = true := by
  decide +kernel
def t46112 : CertTree := (.branch false t81950 [(2,t81951),(6,t81952),(9,t81953)])
theorem t46112_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,9,6,0,4] [] [] t46112 = true := by
  dsimp only [t46112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81950_ok,t81951_ok,t81952_ok,t81953_ok]
  decide +kernel
def t46111 : CertTree := (.branch false t81946 [(2,t81947),(7,t81948),(9,t81949)])
theorem t46111_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,9,0,6,0,4] [] [] t46111 = true := by
  dsimp only [t46111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81946_ok,t81947_ok,t81948_ok,t81949_ok]
  decide +kernel
def t46110 : CertTree := (.conflictDup 0 3 4 6)
theorem t46110_ok : checkTreeNode 12 85 10 [1,2,9,8,5,7,0,0,6,0,4] [] [] t46110 = true := by
  decide +kernel
def t46109 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46109_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,0,6,0,4] [9] [] t46109 = true := by
  decide +kernel
def t46108 : CertTree := (.branch false t81942 [(2,t81943),(5,t81944),(6,t81945)])
theorem t46108_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,8,6,9,4] [] [] t46108 = true := by
  dsimp only [t46108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81942_ok,t81943_ok,t81944_ok,t81945_ok]
  decide +kernel
def t46107 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t46107_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,9,8,6,0,4] [] [] t46107 = true := by
  decide +kernel
def t46106 : CertTree := (.conflictDup 4 6 7 9)
theorem t46106_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,0,8,6,0,4] [] [] t46106 = true := by
  decide +kernel
def t46105 : CertTree := (.conflictDup 0 3 3 5)
theorem t46105_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,0,8,6,0,4] [] [] t46105 = true := by
  decide +kernel
def t46104 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t46104_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,8,6,0,4] [9] [] t46104 = true := by
  decide +kernel
def t46103 : CertTree := (.branch false t81938 [(2,t81939),(5,t81940),(7,t81941)])
theorem t46103_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,0,6,9,4] [] [] t46103 = true := by
  dsimp only [t46103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81938_ok,t81939_ok,t81940_ok,t81941_ok]
  decide +kernel
def t46102 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t46102_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,9,6,0,4] [] [] t46102 = true := by
  decide +kernel
def t46101 : CertTree := (.branch false t81934 [(2,t81935),(7,t81936),(9,t81937)])
theorem t46101_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,8,0,6,0,4] [] [] t46101 = true := by
  dsimp only [t46101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81934_ok,t81935_ok,t81936_ok,t81937_ok]
  decide +kernel
def t46100 : CertTree := (.conflictDup 0 3 3 5)
theorem t46100_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,8,0,6,0,4] [] [] t46100 = true := by
  decide +kernel
def t46099 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46099_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,0,6,0,4] [9] [] t46099 = true := by
  decide +kernel
def t46098 : CertTree := (.conflictDup 4 6 9 11)
theorem t46098_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,0,6,9,4] [] [] t46098 = true := by
  decide +kernel
def t46097 : CertTree := (.branch false t81930 [(2,t81931),(6,t81932),(9,t81933)])
theorem t46097_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,9,6,0,4] [] [] t46097 = true := by
  dsimp only [t46097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81930_ok,t81931_ok,t81932_ok,t81933_ok]
  decide +kernel
def t46096 : CertTree := (.branch false t81926 [(2,t81927),(7,t81928),(9,t81929)])
theorem t46096_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,9,0,6,0,4] [] [] t46096 = true := by
  dsimp only [t46096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81926_ok,t81927_ok,t81928_ok,t81929_ok]
  decide +kernel
def t46095 : CertTree := (.conflictDup 0 3 3 5)
theorem t46095_ok : checkTreeNode 12 85 10 [1,2,9,7,5,8,0,0,6,0,4] [] [] t46095 = true := by
  decide +kernel
def t46094 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46094_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,0,6,0,4] [9] [] t46094 = true := by
  decide +kernel
def t23480 : CertTree := (.branch false t46154 [(2,t46155),(3,t46156),(5,t46157),(6,t46158)])
theorem t23480_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,8,6,7,4] [] [] t23480 = true := by
  dsimp only [t23480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46154_ok,t46155_ok,t46156_ok,t46157_ok,t46158_ok]
  decide +kernel
def t23479 : CertTree := (.branch false t46149 [(2,t46150),(3,t46151),(5,t46152),(7,t46153)])
theorem t23479_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,0,6,7,4] [] [] t23479 = true := by
  dsimp only [t23479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46149_ok,t46150_ok,t46151_ok,t46152_ok,t46153_ok]
  decide +kernel
def t23478 : CertTree := (.conflictDup 4 6 8 10)
theorem t23478_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,0,6,7,4] [] [] t23478 = true := by
  decide +kernel
def t23477 : CertTree := (.conflictDup 3 5 8 10)
theorem t23477_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,0,6,7,4] [] [] t23477 = true := by
  decide +kernel
def t23476 : CertTree := (.conflictDup 0 3 9 11)
theorem t23476_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,0,6,7,4] [] [] t23476 = true := by
  decide +kernel
def t23475 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t23475_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,0,6,7,4] [8] [] t23475 = true := by
  decide +kernel
def t23474 : CertTree := (.branch false t46144 [(2,t46145),(3,t46146),(5,t46147),(6,t46148)])
theorem t23474_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,7,6,8,4] [] [] t23474 = true := by
  dsimp only [t23474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46144_ok,t46145_ok,t46146_ok,t46147_ok,t46148_ok]
  decide +kernel
def t23473 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23473_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,7,6,0,4] [] [] t23473 = true := by
  decide +kernel
def t23472 : CertTree := (.conflictDup 4 6 7 9)
theorem t23472_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,7,6,0,4] [] [] t23472 = true := by
  decide +kernel
def t23471 : CertTree := (.conflictDup 3 5 7 9)
theorem t23471_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,7,6,0,4] [] [] t23471 = true := by
  decide +kernel
def t23470 : CertTree := (.dual 9999 [(714,p 0x172d4916a4154c831468a41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb94a4913463142108),(714,p 0x16a50f3463142108)] [])
theorem t23470_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,7,6,0,4] [] [] t23470 = true := by
  decide +kernel
def t23469 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t23469_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,7,6,0,4] [8] [] t23469 = true := by
  decide +kernel
def t23468 : CertTree := (.branch false t46139 [(2,t46140),(3,t46141),(5,t46142),(7,t46143)])
theorem t23468_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,6,8,4] [] [] t23468 = true := by
  dsimp only [t23468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46139_ok,t46140_ok,t46141_ok,t46142_ok,t46143_ok]
  decide +kernel
def t23467 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23467_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,8,6,0,4] [] [] t23467 = true := by
  decide +kernel
def t23466 : CertTree := (.branch false t46134 [(2,t46135),(3,t46136),(7,t46137),(9,t46138)])
theorem t23466_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,7,0,6,0,4] [] [] t23466 = true := by
  dsimp only [t23466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46134_ok,t46135_ok,t46136_ok,t46137_ok,t46138_ok]
  decide +kernel
def t23465 : CertTree := (.branch false t46129 [(2,t46130),(5,t46131),(7,t46132),(9,t46133)])
theorem t23465_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,7,0,6,0,4] [] [] t23465 = true := by
  dsimp only [t23465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46129_ok,t46130_ok,t46131_ok,t46132_ok,t46133_ok]
  decide +kernel
def t23464 : CertTree := (.branch false t46124 [(3,t46125),(5,t46126),(7,t46127),(9,t46128)])
theorem t23464_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,7,0,6,0,4] [] [] t23464 = true := by
  dsimp only [t23464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46124_ok,t46125_ok,t46126_ok,t46127_ok,t46128_ok]
  decide +kernel
def t23463 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t23463_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,6,0,4] [8] [] t23463 = true := by
  decide +kernel
def t23462 : CertTree := (.conflictDup 4 6 9 11)
theorem t23462_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,6,8,4] [] [] t23462 = true := by
  decide +kernel
def t23461 : CertTree := (.branch false t46119 [(2,t46120),(3,t46121),(6,t46122),(9,t46123)])
theorem t23461_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,8,6,0,4] [] [] t23461 = true := by
  dsimp only [t23461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46119_ok,t46120_ok,t46121_ok,t46122_ok,t46123_ok]
  decide +kernel
def t23460 : CertTree := (.branch false t46114 [(2,t46115),(3,t46116),(7,t46117),(9,t46118)])
theorem t23460_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,8,0,6,0,4] [] [] t23460 = true := by
  dsimp only [t23460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46114_ok,t46115_ok,t46116_ok,t46117_ok,t46118_ok]
  decide +kernel
def t23459 : CertTree := (.branch false t46109 [(2,t46110),(6,t46111),(7,t46112),(9,t46113)])
theorem t23459_ok : checkTreeNode 12 85 9 [1,2,0,8,5,7,0,0,6,0,4] [] [] t23459 = true := by
  dsimp only [t23459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46109_ok,t46110_ok,t46111_ok,t46112_ok,t46113_ok]
  decide +kernel
def t23458 : CertTree := (.dual 16 [(1,p 0x172d492e992730839478c41862083102),(3,p 0x5a9444739c2108),(4,p 0x294a2239ce)] [])
theorem t23458_ok : checkTreeNode 12 85 9 [1,2,8,0,5,7,0,0,6,0,4] [] [] t23458 = true := by
  decide +kernel
def t23457 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t23457_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,6,0,4] [8] [] t23457 = true := by
  decide +kernel
def t23456 : CertTree := (.conflictDup 3 5 9 11)
theorem t23456_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,0,6,8,4] [] [] t23456 = true := by
  decide +kernel
def t23455 : CertTree := (.branch false t46104 [(2,t46105),(5,t46106),(6,t46107),(9,t46108)])
theorem t23455_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,8,6,0,4] [] [] t23455 = true := by
  dsimp only [t23455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46104_ok,t46105_ok,t46106_ok,t46107_ok,t46108_ok]
  decide +kernel
def t23454 : CertTree := (.branch false t46099 [(2,t46100),(5,t46101),(7,t46102),(9,t46103)])
theorem t23454_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,8,0,6,0,4] [] [] t23454 = true := by
  dsimp only [t23454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46099_ok,t46100_ok,t46101_ok,t46102_ok,t46103_ok]
  decide +kernel
def t23453 : CertTree := (.branch false t46094 [(2,t46095),(6,t46096),(7,t46097),(9,t46098)])
theorem t23453_ok : checkTreeNode 12 85 9 [1,2,0,7,5,8,0,0,6,0,4] [] [] t23453 = true := by
  dsimp only [t23453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46094_ok,t46095_ok,t46096_ok,t46097_ok,t46098_ok]
  decide +kernel
def t23452 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t23452_ok : checkTreeNode 12 85 9 [1,2,8,7,5,0,0,0,6,0,4] [] [] t23452 = true := by
  decide +kernel
def t23451 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t23451_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,0,6,0,4] [8] [] t23451 = true := by
  decide +kernel
def t11287 : CertTree := (.branch false t23475 [(2,t23476),(3,t23477),(5,t23478),(6,t23479),(7,t23480)])
theorem t11287_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,6,7,4] [] [] t11287 = true := by
  dsimp only [t11287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23475_ok,t23476_ok,t23477_ok,t23478_ok,t23479_ok,t23480_ok]
  decide +kernel
def t11286 : CertTree := (.branch false t23469 [(2,t23470),(3,t23471),(5,t23472),(6,t23473),(9,t23474)])
theorem t11286_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,7,6,0,4] [] [] t11286 = true := by
  dsimp only [t11286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23469_ok,t23470_ok,t23471_ok,t23472_ok,t23473_ok,t23474_ok]
  decide +kernel
def t11285 : CertTree := (.branch false t23463 [(2,t23464),(3,t23465),(5,t23466),(7,t23467),(9,t23468)])
theorem t11285_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,0,6,0,4] [] [] t11285 = true := by
  dsimp only [t11285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23463_ok,t23464_ok,t23465_ok,t23466_ok,t23467_ok,t23468_ok]
  decide +kernel
def t11284 : CertTree := (.branch false t23457 [(2,t23458),(3,t23459),(6,t23460),(7,t23461),(9,t23462)])
theorem t11284_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,0,6,0,4] [] [] t11284 = true := by
  dsimp only [t11284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23457_ok,t23458_ok,t23459_ok,t23460_ok,t23461_ok,t23462_ok]
  decide +kernel
def t11283 : CertTree := (.branch false t23451 [(2,t23452),(5,t23453),(6,t23454),(7,t23455),(9,t23456)])
theorem t11283_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,0,6,0,4] [] [] t11283 = true := by
  dsimp only [t11283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23451_ok,t23452_ok,t23453_ok,t23454_ok,t23455_ok,t23456_ok]
  decide +kernel
def t11282 : CertTree := (.dual 10000 [(1111,p 0x2e5a925533c731468a41852082902),(4445,p 0xa52889e318c)] [])
theorem t11282_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,0,6,0,4] [] [] t11282 = true := by
  decide +kernel
def t11281 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t11281_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,6,0,4] [7] [] t11281 = true := by
  decide +kernel
def t4565 : CertTree := (.dual 1 [(1,p 0x154d11ce7162108)] [])
theorem t4565_ok : checkTreeNode 12 85 7 [1,2,6,0,0,5,0,0,0,0,4] [] [] t4565 = true := by
  decide +kernel
def t4564 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t4564_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,0,0,4] [6] [] t4564 = true := by
  decide +kernel
def t4562 : CertTree := (.branch false t11281 [(2,t11282),(3,t11283),(5,t11284),(6,t11285),(7,t11286),(9,t11287)])
theorem t4562_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,6,0,4] [] [] t4562 = true := by
  dsimp only [t4562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11281_ok,t11282_ok,t11283_ok,t11284_ok,t11285_ok,t11286_ok,t11287_ok]
  decide +kernel
end Pure12L85
