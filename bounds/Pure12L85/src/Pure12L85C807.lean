import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210470 : CertTree := (.conflictDup 0 4 8 11)
theorem t210470_ok : checkTreeNode 12 85 17 [1,3,9,11,7,14,5,10,16,6,2] [] [] t210470 = true := by
  decide +kernel
def t210469 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210469_ok : checkTreeNode 12 85 17 [1,3,9,11,7,14,5,10,0,6,2] [16] [] t210469 = true := by
  decide +kernel
def t210468 : CertTree := (.conflictDup 0 4 8 11)
theorem t210468_ok : checkTreeNode 12 85 17 [1,3,9,11,7,10,5,14,16,6,2] [] [] t210468 = true := by
  decide +kernel
def t210467 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210467_ok : checkTreeNode 12 85 17 [1,3,9,11,7,10,5,14,0,6,2] [16] [] t210467 = true := by
  decide +kernel
def t209022 : CertTree := (.branch false t210469 [(8,t210470)])
theorem t209022_ok : checkTreeNode 12 85 16 [1,3,9,11,7,14,5,10,0,6,2] [] [] t209022 = true := by
  dsimp only [t209022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210469_ok,t210470_ok]
  decide +kernel
def t209021 : CertTree := (.branch false t210467 [(8,t210468)])
theorem t209021_ok : checkTreeNode 12 85 16 [1,3,9,11,7,10,5,14,0,6,2] [] [] t209021 = true := by
  dsimp only [t209021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210467_ok,t210468_ok]
  decide +kernel
def t209007 : CertTree := (.conflictDup 1 3 8 10)
theorem t209007_ok : checkTreeNode 12 85 16 [1,3,15,10,6,8,5,12,11,7,2] [] [] t209007 = true := by
  decide +kernel
def t209006 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209006_ok : checkTreeNode 12 85 16 [1,3,0,10,6,8,5,12,11,7,2] [15] [] t209006 = true := by
  decide +kernel
def t204402 : CertTree := (.conflictDup 5 7 8 11)
theorem t204402_ok : checkTreeNode 12 85 15 [1,3,9,0,7,14,5,10,11,6,2] [] [] t204402 = true := by
  decide +kernel
def t204401 : CertTree := (.conflictDup 0 4 7 10)
theorem t204401_ok : checkTreeNode 12 85 15 [1,3,9,14,7,0,5,10,11,6,2] [] [] t204401 = true := by
  decide +kernel
def t204400 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204400_ok : checkTreeNode 12 85 15 [1,3,9,0,7,0,5,10,11,6,2] [14] [] t204400 = true := by
  decide +kernel
def t204399 : CertTree := (.conflictDup 2 4 8 10)
theorem t204399_ok : checkTreeNode 12 85 15 [1,3,9,11,7,0,5,10,14,6,2] [] [] t204399 = true := by
  decide +kernel
def t204398 : CertTree := (.advance 6 8 t209022)
theorem t204398_ok : checkTreeNode 12 85 15 [1,3,9,11,7,14,5,10,0,6,2] [] [] t204398 = true := by
  dsimp only [t204398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209022_ok]
  decide +kernel
def t204397 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204397_ok : checkTreeNode 12 85 15 [1,3,9,11,7,0,5,10,0,6,2] [14] [] t204397 = true := by
  decide +kernel
def t204396 : CertTree := (.conflictDup 4 7 8 11)
theorem t204396_ok : checkTreeNode 12 85 15 [1,3,9,11,7,10,5,0,14,6,2] [] [] t204396 = true := by
  decide +kernel
def t204395 : CertTree := (.advance 5 7 t209021)
theorem t204395_ok : checkTreeNode 12 85 15 [1,3,9,11,7,10,5,14,0,6,2] [] [] t204395 = true := by
  dsimp only [t204395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209021_ok]
  decide +kernel
def t204394 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t204394_ok : checkTreeNode 12 85 15 [1,3,9,11,7,10,5,0,0,6,2] [14] [] t204394 = true := by
  decide +kernel
def t204393 : CertTree := (.conflictDup 1 4 8 11)
theorem t204393_ok : checkTreeNode 12 85 15 [1,3,9,10,7,0,5,11,14,6,2] [] [] t204393 = true := by
  decide +kernel
def t204392 : CertTree := (.conflictDup 0 5 5 8)
theorem t204392_ok : checkTreeNode 12 85 15 [1,3,9,10,7,14,5,11,0,6,2] [] [] t204392 = true := by
  decide +kernel
def t204391 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204391_ok : checkTreeNode 12 85 15 [1,3,9,10,7,0,5,11,0,6,2] [14] [] t204391 = true := by
  decide +kernel
def t204336 : CertTree := (.branch false t209006 [(2,t209007)])
theorem t204336_ok : checkTreeNode 12 85 15 [1,3,0,10,6,8,5,12,11,7,2] [] [] t204336 = true := by
  dsimp only [t204336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209006_ok,t209007_ok]
  decide +kernel
def t204335 : CertTree := (.conflictDup 5 7 8 11)
theorem t204335_ok : checkTreeNode 12 85 15 [1,3,8,0,6,14,5,13,10,7,2] [] [] t204335 = true := by
  decide +kernel
def t204334 : CertTree := (.conflictDup 0 5 7 11)
theorem t204334_ok : checkTreeNode 12 85 15 [1,3,8,14,6,0,5,13,10,7,2] [] [] t204334 = true := by
  decide +kernel
def t204333 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204333_ok : checkTreeNode 12 85 15 [1,3,8,0,6,0,5,13,10,7,2] [14] [] t204333 = true := by
  decide +kernel
def t193152 : CertTree := (.branch false t204400 [(3,t204401),(5,t204402)])
theorem t193152_ok : checkTreeNode 12 85 14 [1,3,9,0,7,0,5,10,11,6,2] [] [] t193152 = true := by
  dsimp only [t193152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204400_ok,t204401_ok,t204402_ok]
  decide +kernel
def t193151 : CertTree := (.branch false t204397 [(5,t204398),(8,t204399)])
theorem t193151_ok : checkTreeNode 12 85 14 [1,3,9,11,7,0,5,10,0,6,2] [] [] t193151 = true := by
  dsimp only [t193151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204397_ok,t204398_ok,t204399_ok]
  decide +kernel
def t193150 : CertTree := (.branch false t204394 [(7,t204395),(8,t204396)])
theorem t193150_ok : checkTreeNode 12 85 14 [1,3,9,11,7,10,5,0,0,6,2] [] [] t193150 = true := by
  dsimp only [t193150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204394_ok,t204395_ok,t204396_ok]
  decide +kernel
def t193149 : CertTree := (.branch false t204391 [(5,t204392),(8,t204393)])
theorem t193149_ok : checkTreeNode 12 85 14 [1,3,9,10,7,0,5,11,0,6,2] [] [] t193149 = true := by
  dsimp only [t193149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204391_ok,t204392_ok,t204393_ok]
  decide +kernel
def t193037 : CertTree := (.advance 4 6 t204336)
theorem t193037_ok : checkTreeNode 12 85 14 [1,3,0,10,6,8,5,12,11,7,2] [] [] t193037 = true := by
  dsimp only [t193037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204336_ok]
  decide +kernel
def t193036 : CertTree := (.conflictDup 1 5 7 10)
theorem t193036_ok : checkTreeNode 12 85 14 [1,3,13,8,6,10,5,12,11,7,2] [] [] t193036 = true := by
  decide +kernel
def t193035 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193035_ok : checkTreeNode 12 85 14 [1,3,0,8,6,10,5,12,11,7,2] [13] [] t193035 = true := by
  decide +kernel
def t193034 : CertTree := (.branch false t204333 [(3,t204334),(5,t204335)])
theorem t193034_ok : checkTreeNode 12 85 14 [1,3,8,0,6,0,5,13,10,7,2] [] [] t193034 = true := by
  dsimp only [t193034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204333_ok,t204334_ok,t204335_ok]
  decide +kernel
def t193033 : CertTree := (.conflictDup 4 6 8 11)
theorem t193033_ok : checkTreeNode 12 85 14 [1,3,8,0,6,13,5,0,10,7,2] [] [] t193033 = true := by
  decide +kernel
def t193032 : CertTree := (.conflictDup 3 5 8 11)
theorem t193032_ok : checkTreeNode 12 85 14 [1,3,8,13,6,0,5,0,10,7,2] [] [] t193032 = true := by
  decide +kernel
def t193031 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t193031_ok : checkTreeNode 12 85 14 [1,3,8,0,6,0,5,0,10,7,2] [13] [] t193031 = true := by
  decide +kernel
def t170021 : CertTree := (.conflictDup 5 7 8 11)
theorem t170021_ok : checkTreeNode 12 85 13 [1,3,10,0,7,12,5,11,9,6,2] [] [] t170021 = true := by
  decide +kernel
def t170020 : CertTree := (.conflictDup 0 4 7 10)
theorem t170020_ok : checkTreeNode 12 85 13 [1,3,10,12,7,0,5,11,9,6,2] [] [] t170020 = true := by
  decide +kernel
def t170019 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t170019_ok : checkTreeNode 12 85 13 [1,3,10,0,7,0,5,11,9,6,2] [12] [] t170019 = true := by
  decide +kernel
def t170018 : CertTree := (.conflictDup 6 8 8 11)
theorem t170018_ok : checkTreeNode 12 85 13 [1,3,10,11,7,0,5,12,9,6,2] [] [] t170018 = true := by
  decide +kernel
def t170017 : CertTree := (.conflictDup 5 7 8 11)
theorem t170017_ok : checkTreeNode 12 85 13 [1,3,10,11,7,12,5,0,9,6,2] [] [] t170017 = true := by
  decide +kernel
def t170016 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t170016_ok : checkTreeNode 12 85 13 [1,3,10,11,7,0,5,0,9,6,2] [12] [] t170016 = true := by
  decide +kernel
def t170015 : CertTree := (.conflictDup 3 5 8 10)
theorem t170015_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,5,9,12,6,2] [] [] t170015 = true := by
  decide +kernel
def t170014 : CertTree := (.conflictDup 1 3 5 7)
theorem t170014_ok : checkTreeNode 12 85 13 [1,3,12,11,7,10,5,9,0,6,2] [] [] t170014 = true := by
  decide +kernel
def t170013 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170013_ok : checkTreeNode 12 85 13 [1,3,0,11,7,10,5,9,0,6,2] [12] [] t170013 = true := by
  decide +kernel
def t170012 : CertTree := (.conflictDup 4 6 8 10)
theorem t170012_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,5,9,12,6,2] [] [] t170012 = true := by
  decide +kernel
def t170011 : CertTree := (.conflictDup 1 4 5 8)
theorem t170011_ok : checkTreeNode 12 85 13 [1,3,12,10,7,11,5,9,0,6,2] [] [] t170011 = true := by
  decide +kernel
def t170010 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170010_ok : checkTreeNode 12 85 13 [1,3,0,10,7,11,5,9,0,6,2] [12] [] t170010 = true := by
  decide +kernel
def t170009 : CertTree := (.conflictDup 3 5 8 10)
theorem t170009_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,5,10,12,6,2] [] [] t170009 = true := by
  decide +kernel
def t170008 : CertTree := (.conflictDup 1 3 6 8)
theorem t170008_ok : checkTreeNode 12 85 13 [1,3,12,11,7,9,5,10,0,6,2] [] [] t170008 = true := by
  decide +kernel
def t170007 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170007_ok : checkTreeNode 12 85 13 [1,3,0,11,7,9,5,10,0,6,2] [12] [] t170007 = true := by
  decide +kernel
def t170006 : CertTree := (.conflictDup 4 6 8 11)
theorem t170006_ok : checkTreeNode 12 85 13 [1,3,0,9,7,12,5,10,11,6,2] [] [] t170006 = true := by
  decide +kernel
def t170005 : CertTree := (.conflictDup 2 4 7 9)
theorem t170005_ok : checkTreeNode 12 85 13 [1,3,12,9,7,0,5,10,11,6,2] [] [] t170005 = true := by
  decide +kernel
def t170004 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170004_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,5,10,11,6,2] [12] [] t170004 = true := by
  decide +kernel
def t170003 : CertTree := (.advance 0 3 t193152)
theorem t170003_ok : checkTreeNode 12 85 13 [1,3,9,0,7,0,5,10,11,6,2] [] [] t170003 = true := by
  dsimp only [t170003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193152_ok]
  decide +kernel
def t170002 : CertTree := (.advance 0 3 t193151)
theorem t170002_ok : checkTreeNode 12 85 13 [1,3,9,11,7,0,5,10,0,6,2] [] [] t170002 = true := by
  dsimp only [t170002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193151_ok]
  decide +kernel
def t170001 : CertTree := (.advance 0 3 t193150)
theorem t170001_ok : checkTreeNode 12 85 13 [1,3,9,11,7,10,5,0,0,6,2] [] [] t170001 = true := by
  dsimp only [t170001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193150_ok]
  decide +kernel
def t170000 : CertTree := (.advance 0 3 t193149)
theorem t170000_ok : checkTreeNode 12 85 13 [1,3,9,10,7,0,5,11,0,6,2] [] [] t170000 = true := by
  dsimp only [t170000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193149_ok]
  decide +kernel
def t169999 : CertTree := (.conflictDup 3 5 8 11)
theorem t169999_ok : checkTreeNode 12 85 13 [1,3,0,7,12,10,5,9,11,6,2] [] [] t169999 = true := by
  decide +kernel
def t169998 : CertTree := (.conflictDup 2 4 8 11)
theorem t169998_ok : checkTreeNode 12 85 13 [1,3,12,7,0,10,5,9,11,6,2] [] [] t169998 = true := by
  decide +kernel
def t169997 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169997_ok : checkTreeNode 12 85 13 [1,3,0,7,0,10,5,9,11,6,2] [12] [] t169997 = true := by
  decide +kernel
def t169996 : CertTree := (.conflictDup 3 5 8 10)
theorem t169996_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,5,9,12,6,2] [] [] t169996 = true := by
  decide +kernel
def t169995 : CertTree := (.conflictDup 1 3 5 7)
theorem t169995_ok : checkTreeNode 12 85 13 [1,3,12,7,11,10,5,9,0,6,2] [] [] t169995 = true := by
  decide +kernel
def t169994 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169994_ok : checkTreeNode 12 85 13 [1,3,0,7,11,10,5,9,0,6,2] [12] [] t169994 = true := by
  decide +kernel
def t169993 : CertTree := (.conflictDup 4 6 7 9)
theorem t169993_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,5,9,12,6,2] [] [] t169993 = true := by
  decide +kernel
def t169992 : CertTree := (.conflictDup 0 3 5 7)
theorem t169992_ok : checkTreeNode 12 85 13 [1,3,12,7,10,11,5,9,0,6,2] [] [] t169992 = true := by
  decide +kernel
def t169991 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169991_ok : checkTreeNode 12 85 13 [1,3,0,7,10,11,5,9,0,6,2] [12] [] t169991 = true := by
  decide +kernel
def t169990 : CertTree := (.conflictDup 3 5 8 11)
theorem t169990_ok : checkTreeNode 12 85 13 [1,3,0,7,12,9,5,10,11,6,2] [] [] t169990 = true := by
  decide +kernel
def t169989 : CertTree := (.conflictDup 2 4 8 11)
theorem t169989_ok : checkTreeNode 12 85 13 [1,3,12,7,0,9,5,10,11,6,2] [] [] t169989 = true := by
  decide +kernel
def t169988 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169988_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,5,10,11,6,2] [12] [] t169988 = true := by
  decide +kernel
def t169987 : CertTree := (.conflictDup 4 6 8 11)
theorem t169987_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,5,10,12,6,2] [] [] t169987 = true := by
  decide +kernel
def t169986 : CertTree := (.conflictDup 1 3 6 8)
theorem t169986_ok : checkTreeNode 12 85 13 [1,3,12,7,11,9,5,10,0,6,2] [] [] t169986 = true := by
  decide +kernel
def t169985 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169985_ok : checkTreeNode 12 85 13 [1,3,0,7,11,9,5,10,0,6,2] [12] [] t169985 = true := by
  decide +kernel
def t169984 : CertTree := (.conflictDup 3 7 7 11)
theorem t169984_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,5,11,12,6,2] [] [] t169984 = true := by
  decide +kernel
def t169983 : CertTree := (.conflictDup 0 3 6 8)
theorem t169983_ok : checkTreeNode 12 85 13 [1,3,12,7,10,9,5,11,0,6,2] [] [] t169983 = true := by
  decide +kernel
def t169982 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169982_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,5,11,0,6,2] [12] [] t169982 = true := by
  decide +kernel
def t169981 : CertTree := (.conflictDup 5 7 8 10)
theorem t169981_ok : checkTreeNode 12 85 13 [1,3,0,7,9,12,5,10,11,6,2] [] [] t169981 = true := by
  decide +kernel
def t169980 : CertTree := (.conflictDup 2 4 8 11)
theorem t169980_ok : checkTreeNode 12 85 13 [1,3,12,7,9,0,5,10,11,6,2] [] [] t169980 = true := by
  decide +kernel
def t169979 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169979_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,5,10,11,6,2] [12] [] t169979 = true := by
  decide +kernel
def t169833 : CertTree := (.conflictDup 5 7 8 11)
theorem t169833_ok : checkTreeNode 12 85 13 [1,3,10,0,6,12,5,11,8,7,2] [] [] t169833 = true := by
  decide +kernel
def t169832 : CertTree := (.conflictDup 2 5 7 11)
theorem t169832_ok : checkTreeNode 12 85 13 [1,3,10,12,6,0,5,11,8,7,2] [] [] t169832 = true := by
  decide +kernel
def t169831 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t169831_ok : checkTreeNode 12 85 13 [1,3,10,0,6,0,5,11,8,7,2] [12] [] t169831 = true := by
  decide +kernel
def t169830 : CertTree := (.conflictDup 5 7 8 10)
theorem t169830_ok : checkTreeNode 12 85 13 [1,3,11,0,6,12,5,8,10,7,2] [] [] t169830 = true := by
  decide +kernel
def t169829 : CertTree := (.conflictDup 0 4 7 11)
theorem t169829_ok : checkTreeNode 12 85 13 [1,3,11,12,6,0,5,8,10,7,2] [] [] t169829 = true := by
  decide +kernel
def t169828 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t169828_ok : checkTreeNode 12 85 13 [1,3,11,0,6,0,5,8,10,7,2] [12] [] t169828 = true := by
  decide +kernel
def t169827 : CertTree := (.conflictDup 3 5 8 10)
theorem t169827_ok : checkTreeNode 12 85 13 [1,3,0,12,6,10,5,8,11,7,2] [] [] t169827 = true := by
  decide +kernel
def t169826 : CertTree := (.conflictDup 1 3 5 7)
theorem t169826_ok : checkTreeNode 12 85 13 [1,3,12,0,6,10,5,8,11,7,2] [] [] t169826 = true := by
  decide +kernel
def t169825 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169825_ok : checkTreeNode 12 85 13 [1,3,0,0,6,10,5,8,11,7,2] [12] [] t169825 = true := by
  decide +kernel
def t169824 : CertTree := (.conflictDup 4 7 8 11)
theorem t169824_ok : checkTreeNode 12 85 13 [1,3,0,11,6,10,5,8,12,7,2] [] [] t169824 = true := by
  decide +kernel
def t169823 : CertTree := (.conflictDup 2 4 5 8)
theorem t169823_ok : checkTreeNode 12 85 13 [1,3,12,11,6,10,5,8,0,7,2] [] [] t169823 = true := by
  decide +kernel
def t169822 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169822_ok : checkTreeNode 12 85 13 [1,3,0,11,6,10,5,8,0,7,2] [12] [] t169822 = true := by
  decide +kernel
def t169821 : CertTree := (.conflictDup 4 6 8 10)
theorem t169821_ok : checkTreeNode 12 85 13 [1,3,0,10,6,12,5,8,11,7,2] [] [] t169821 = true := by
  decide +kernel
def t169820 : CertTree := (.conflictDup 2 5 7 11)
theorem t169820_ok : checkTreeNode 12 85 13 [1,3,12,10,6,0,5,8,11,7,2] [] [] t169820 = true := by
  decide +kernel
def t169819 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169819_ok : checkTreeNode 12 85 13 [1,3,0,10,6,0,5,8,11,7,2] [12] [] t169819 = true := by
  decide +kernel
def t169818 : CertTree := (.conflictDup 2 4 8 11)
theorem t169818_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,5,8,12,7,2] [] [] t169818 = true := by
  decide +kernel
def t169817 : CertTree := (.conflictDup 0 4 5 8)
theorem t169817_ok : checkTreeNode 12 85 13 [1,3,11,10,6,12,5,8,0,7,2] [] [] t169817 = true := by
  decide +kernel
def t169816 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t169816_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,5,8,0,7,2] [12] [] t169816 = true := by
  decide +kernel
def t169815 : CertTree := (.conflictDup 3 5 8 10)
theorem t169815_ok : checkTreeNode 12 85 13 [1,3,0,12,6,8,5,10,11,7,2] [] [] t169815 = true := by
  decide +kernel
def t169814 : CertTree := (.conflictDup 1 3 6 8)
theorem t169814_ok : checkTreeNode 12 85 13 [1,3,12,0,6,8,5,10,11,7,2] [] [] t169814 = true := by
  decide +kernel
def t169813 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169813_ok : checkTreeNode 12 85 13 [1,3,0,0,6,8,5,10,11,7,2] [12] [] t169813 = true := by
  decide +kernel
def t169812 : CertTree := (.conflictDup 4 7 8 10)
theorem t169812_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,5,10,12,7,2] [] [] t169812 = true := by
  decide +kernel
def t169811 : CertTree := (.conflictDup 1 3 6 8)
theorem t169811_ok : checkTreeNode 12 85 13 [1,3,12,11,6,8,5,10,0,7,2] [] [] t169811 = true := by
  decide +kernel
def t169810 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169810_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,5,10,0,7,2] [12] [] t169810 = true := by
  decide +kernel
def t169809 : CertTree := (.advance 5 7 t193037)
theorem t169809_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,5,12,11,7,2] [] [] t169809 = true := by
  dsimp only [t169809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193037_ok]
  decide +kernel
def t169808 : CertTree := (.conflictDup 0 3 3 5)
theorem t169808_ok : checkTreeNode 12 85 13 [1,3,12,10,6,8,5,0,11,7,2] [] [] t169808 = true := by
  decide +kernel
def t169807 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169807_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,5,0,11,7,2] [12] [] t169807 = true := by
  decide +kernel
def t169806 : CertTree := (.conflictDup 5 7 8 10)
theorem t169806_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,5,11,10,7,2] [] [] t169806 = true := by
  decide +kernel
def t169805 : CertTree := (.conflictDup 0 5 7 11)
theorem t169805_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,5,11,10,7,2] [] [] t169805 = true := by
  decide +kernel
def t169804 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169804_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,5,11,10,7,2] [12] [] t169804 = true := by
  decide +kernel
def t169803 : CertTree := (.conflictDup 4 6 8 10)
theorem t169803_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,5,10,11,7,2] [] [] t169803 = true := by
  decide +kernel
def t169802 : CertTree := (.conflictDup 2 4 8 11)
theorem t169802_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,5,10,11,7,2] [] [] t169802 = true := by
  decide +kernel
def t169801 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169801_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,5,10,11,7,2] [12] [] t169801 = true := by
  decide +kernel
def t169800 : CertTree := (.conflictDup 4 7 7 9)
theorem t169800_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,5,10,12,7,2] [] [] t169800 = true := by
  decide +kernel
def t169799 : CertTree := (.conflictDup 1 3 6 8)
theorem t169799_ok : checkTreeNode 12 85 13 [1,3,12,8,6,11,5,10,0,7,2] [] [] t169799 = true := by
  decide +kernel
def t169798 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169798_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,5,10,0,7,2] [12] [] t169798 = true := by
  decide +kernel
def t169797 : CertTree := (.branch false t193035 [(2,t193036)])
theorem t169797_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,5,12,11,7,2] [] [] t169797 = true := by
  dsimp only [t169797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193035_ok,t193036_ok]
  decide +kernel
def t169796 : CertTree := (.conflictDup 2 4 8 11)
theorem t169796_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,5,0,11,7,2] [] [] t169796 = true := by
  decide +kernel
def t169795 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169795_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,5,0,11,7,2] [12] [] t169795 = true := by
  decide +kernel
def t169794 : CertTree := (.branch false t193031 [(3,t193032),(5,t193033),(7,t193034)])
theorem t169794_ok : checkTreeNode 12 85 13 [1,3,8,0,6,0,5,0,10,7,2] [] [] t169794 = true := by
  dsimp only [t169794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193031_ok,t193032_ok,t193033_ok,t193034_ok]
  decide +kernel
def t134798 : CertTree := (.branch false t170019 [(3,t170020),(5,t170021)])
theorem t134798_ok : checkTreeNode 12 85 12 [1,3,10,0,7,0,5,11,9,6,2] [] [] t134798 = true := by
  dsimp only [t134798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170019_ok,t170020_ok,t170021_ok]
  decide +kernel
def t134797 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t134797_ok : checkTreeNode 12 85 12 [1,3,10,0,7,11,5,0,9,6,2] [] [] t134797 = true := by
  decide +kernel
def t134796 : CertTree := (.branch false t170016 [(5,t170017),(7,t170018)])
theorem t134796_ok : checkTreeNode 12 85 12 [1,3,10,11,7,0,5,0,9,6,2] [] [] t134796 = true := by
  dsimp only [t134796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170016_ok,t170017_ok,t170018_ok]
  decide +kernel
def t134795 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t134795_ok : checkTreeNode 12 85 12 [1,3,10,0,7,0,5,0,9,6,2] [11] [] t134795 = true := by
  decide +kernel
def t134794 : CertTree := (.conflictDup 4 6 8 11)
theorem t134794_ok : checkTreeNode 12 85 12 [1,3,0,0,7,11,5,9,10,6,2] [] [] t134794 = true := by
  decide +kernel
def t134793 : CertTree := (.conflictDup 3 5 8 11)
theorem t134793_ok : checkTreeNode 12 85 12 [1,3,0,11,7,0,5,9,10,6,2] [] [] t134793 = true := by
  decide +kernel
def t134792 : CertTree := (.conflictDup 1 3 6 8)
theorem t134792_ok : checkTreeNode 12 85 12 [1,3,11,0,7,0,5,9,10,6,2] [] [] t134792 = true := by
  decide +kernel
def t134791 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134791_ok : checkTreeNode 12 85 12 [1,3,0,0,7,0,5,9,10,6,2] [11] [] t134791 = true := by
  decide +kernel
def t134790 : CertTree := (.conflictDup 4 6 8 10)
theorem t134790_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,5,9,11,6,2] [] [] t134790 = true := by
  decide +kernel
def t134789 : CertTree := (.branch false t170013 [(2,t170014),(8,t170015)])
theorem t134789_ok : checkTreeNode 12 85 12 [1,3,0,11,7,10,5,9,0,6,2] [] [] t134789 = true := by
  dsimp only [t134789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170013_ok,t170014_ok,t170015_ok]
  decide +kernel
def t134788 : CertTree := (.conflictDup 1 3 6 8)
theorem t134788_ok : checkTreeNode 12 85 12 [1,3,11,0,7,10,5,9,0,6,2] [] [] t134788 = true := by
  decide +kernel
def t134787 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134787_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,5,9,0,6,2] [11] [] t134787 = true := by
  decide +kernel
def t134786 : CertTree := (.conflictDup 3 5 8 10)
theorem t134786_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,5,9,11,6,2] [] [] t134786 = true := by
  decide +kernel
def t134785 : CertTree := (.branch false t170010 [(2,t170011),(8,t170012)])
theorem t134785_ok : checkTreeNode 12 85 12 [1,3,0,10,7,11,5,9,0,6,2] [] [] t134785 = true := by
  dsimp only [t134785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170010_ok,t170011_ok,t170012_ok]
  decide +kernel
def t134784 : CertTree := (.conflictDup 1 3 6 8)
theorem t134784_ok : checkTreeNode 12 85 12 [1,3,11,10,7,0,5,9,0,6,2] [] [] t134784 = true := by
  decide +kernel
def t134783 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134783_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,5,9,0,6,2] [11] [] t134783 = true := by
  decide +kernel
def t134782 : CertTree := (.conflictDup 4 7 7 9)
theorem t134782_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,5,10,11,6,2] [] [] t134782 = true := by
  decide +kernel
def t134781 : CertTree := (.branch false t170007 [(2,t170008),(8,t170009)])
theorem t134781_ok : checkTreeNode 12 85 12 [1,3,0,11,7,9,5,10,0,6,2] [] [] t134781 = true := by
  dsimp only [t134781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170007_ok,t170008_ok,t170009_ok]
  decide +kernel
def t134780 : CertTree := (.conflictDup 0 3 6 8)
theorem t134780_ok : checkTreeNode 12 85 12 [1,3,11,0,7,9,5,10,0,6,2] [] [] t134780 = true := by
  decide +kernel
def t134779 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134779_ok : checkTreeNode 12 85 12 [1,3,0,0,7,9,5,10,0,6,2] [11] [] t134779 = true := by
  decide +kernel
def t134778 : CertTree := (.conflictDup 3 5 8 10)
theorem t134778_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,5,0,11,6,2] [] [] t134778 = true := by
  decide +kernel
def t134777 : CertTree := (.conflictDup 4 6 6 8)
theorem t134777_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,5,11,0,6,2] [] [] t134777 = true := by
  decide +kernel
def t134776 : CertTree := (.conflictDup 1 3 5 7)
theorem t134776_ok : checkTreeNode 12 85 12 [1,3,11,10,7,9,5,0,0,6,2] [] [] t134776 = true := by
  decide +kernel
def t134775 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134775_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,5,0,0,6,2] [11] [] t134775 = true := by
  decide +kernel
def t134774 : CertTree := (.branch false t170004 [(2,t170005),(5,t170006)])
theorem t134774_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,5,10,11,6,2] [] [] t134774 = true := by
  dsimp only [t134774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170004_ok,t170005_ok,t170006_ok]
  decide +kernel
def t134773 : CertTree := (.conflictDup 3 5 5 7)
theorem t134773_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,5,10,0,6,2] [] [] t134773 = true := by
  decide +kernel
def t134772 : CertTree := (.conflictDup 0 3 6 8)
theorem t134772_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,5,10,0,6,2] [] [] t134772 = true := by
  decide +kernel
def t134771 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134771_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,5,10,0,6,2] [11] [] t134771 = true := by
  decide +kernel
def t134770 : CertTree := (.conflictDup 4 6 8 10)
theorem t134770_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,5,0,11,6,2] [] [] t134770 = true := by
  decide +kernel
def t134769 : CertTree := (.conflictDup 3 5 6 8)
theorem t134769_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,5,11,0,6,2] [] [] t134769 = true := by
  decide +kernel
def t134768 : CertTree := (.conflictDup 0 3 5 7)
theorem t134768_ok : checkTreeNode 12 85 12 [1,3,11,9,7,10,5,0,0,6,2] [] [] t134768 = true := by
  decide +kernel
def t134767 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134767_ok : checkTreeNode 12 85 12 [1,3,0,9,7,10,5,0,0,6,2] [11] [] t134767 = true := by
  decide +kernel
def t134766 : CertTree := (.conflictDup 2 4 8 11)
theorem t134766_ok : checkTreeNode 12 85 12 [1,3,10,9,7,0,5,0,11,6,2] [] [] t134766 = true := by
  decide +kernel
def t134765 : CertTree := (.conflictDup 3 5 6 8)
theorem t134765_ok : checkTreeNode 12 85 12 [1,3,10,9,7,0,5,11,0,6,2] [] [] t134765 = true := by
  decide +kernel
def t134764 : CertTree := (.conflictDup 3 5 5 7)
theorem t134764_ok : checkTreeNode 12 85 12 [1,3,10,9,7,11,5,0,0,6,2] [] [] t134764 = true := by
  decide +kernel
def t134763 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t134763_ok : checkTreeNode 12 85 12 [1,3,10,9,7,0,5,0,0,6,2] [11] [] t134763 = true := by
  decide +kernel
def t134762 : CertTree := (.conflictDup 6 8 8 10)
theorem t134762_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,11,10,6,2] [] [] t134762 = true := by
  decide +kernel
def t134761 : CertTree := (.conflictDup 4 6 8 11)
theorem t134761_ok : checkTreeNode 12 85 12 [1,3,9,0,7,11,5,0,10,6,2] [] [] t134761 = true := by
  decide +kernel
def t134760 : CertTree := (.conflictDup 3 5 8 11)
theorem t134760_ok : checkTreeNode 12 85 12 [1,3,9,11,7,0,5,0,10,6,2] [] [] t134760 = true := by
  decide +kernel
def t134759 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t134759_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,0,10,6,2] [11] [] t134759 = true := by
  decide +kernel
def t134758 : CertTree := (.advance 1 3 t170003)
theorem t134758_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,10,11,6,2] [] [] t134758 = true := by
  dsimp only [t134758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170003_ok]
  decide +kernel
def t134757 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t134757_ok : checkTreeNode 12 85 12 [1,3,9,0,7,11,5,10,0,6,2] [] [] t134757 = true := by
  decide +kernel
def t134756 : CertTree := (.advance 1 3 t170002)
theorem t134756_ok : checkTreeNode 12 85 12 [1,3,9,11,7,0,5,10,0,6,2] [] [] t134756 = true := by
  dsimp only [t134756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170002_ok]
  decide +kernel
def t134755 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t134755_ok : checkTreeNode 12 85 12 [1,3,9,0,7,0,5,10,0,6,2] [11] [] t134755 = true := by
  decide +kernel
def t134754 : CertTree := (.conflictDup 4 6 8 10)
theorem t134754_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,5,0,11,6,2] [] [] t134754 = true := by
  decide +kernel
def t134753 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t134753_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,5,11,0,6,2] [] [] t134753 = true := by
  decide +kernel
def t134752 : CertTree := (.advance 1 3 t170001)
theorem t134752_ok : checkTreeNode 12 85 12 [1,3,9,11,7,10,5,0,0,6,2] [] [] t134752 = true := by
  dsimp only [t134752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170001_ok]
  decide +kernel
def t134751 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t134751_ok : checkTreeNode 12 85 12 [1,3,9,0,7,10,5,0,0,6,2] [11] [] t134751 = true := by
  decide +kernel
def t134750 : CertTree := (.conflictDup 2 4 8 11)
theorem t134750_ok : checkTreeNode 12 85 12 [1,3,9,10,7,0,5,0,11,6,2] [] [] t134750 = true := by
  decide +kernel
def t134749 : CertTree := (.advance 1 3 t170000)
theorem t134749_ok : checkTreeNode 12 85 12 [1,3,9,10,7,0,5,11,0,6,2] [] [] t134749 = true := by
  dsimp only [t134749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170000_ok]
  decide +kernel
def t134748 : CertTree := (.conflictDup 0 4 4 7)
theorem t134748_ok : checkTreeNode 12 85 12 [1,3,9,10,7,11,5,0,0,6,2] [] [] t134748 = true := by
  decide +kernel
def t134747 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t134747_ok : checkTreeNode 12 85 12 [1,3,9,10,7,0,5,0,0,6,2] [11] [] t134747 = true := by
  decide +kernel
def t134746 : CertTree := (.conflictDup 5 7 8 10)
theorem t134746_ok : checkTreeNode 12 85 12 [1,3,0,7,0,11,5,9,10,6,2] [] [] t134746 = true := by
  decide +kernel
def t134745 : CertTree := (.conflictDup 3 5 8 11)
theorem t134745_ok : checkTreeNode 12 85 12 [1,3,0,7,11,0,5,9,10,6,2] [] [] t134745 = true := by
  decide +kernel
def t134744 : CertTree := (.conflictDup 2 4 8 11)
theorem t134744_ok : checkTreeNode 12 85 12 [1,3,11,7,0,0,5,9,10,6,2] [] [] t134744 = true := by
  decide +kernel
def t134743 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134743_ok : checkTreeNode 12 85 12 [1,3,0,7,0,0,5,9,10,6,2] [11] [] t134743 = true := by
  decide +kernel
def t134742 : CertTree := (.branch false t169997 [(2,t169998),(4,t169999)])
theorem t134742_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,5,9,11,6,2] [] [] t134742 = true := by
  dsimp only [t134742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169997_ok,t169998_ok,t169999_ok]
  decide +kernel
def t134741 : CertTree := (.branch false t169994 [(2,t169995),(8,t169996)])
theorem t134741_ok : checkTreeNode 12 85 12 [1,3,0,7,11,10,5,9,0,6,2] [] [] t134741 = true := by
  dsimp only [t134741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169994_ok,t169995_ok,t169996_ok]
  decide +kernel
def t134740 : CertTree := (.conflictDup 1 3 6 8)
theorem t134740_ok : checkTreeNode 12 85 12 [1,3,11,7,0,10,5,9,0,6,2] [] [] t134740 = true := by
  decide +kernel
def t134739 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134739_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,5,9,0,6,2] [11] [] t134739 = true := by
  decide +kernel
def t134738 : CertTree := (.conflictDup 3 5 8 10)
theorem t134738_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,5,9,11,6,2] [] [] t134738 = true := by
  decide +kernel
def t134737 : CertTree := (.branch false t169991 [(2,t169992),(8,t169993)])
theorem t134737_ok : checkTreeNode 12 85 12 [1,3,0,7,10,11,5,9,0,6,2] [] [] t134737 = true := by
  dsimp only [t134737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169991_ok,t169992_ok,t169993_ok]
  decide +kernel
def t134736 : CertTree := (.conflictDup 1 3 6 8)
theorem t134736_ok : checkTreeNode 12 85 12 [1,3,11,7,10,0,5,9,0,6,2] [] [] t134736 = true := by
  decide +kernel
def t134735 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134735_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,5,9,0,6,2] [11] [] t134735 = true := by
  decide +kernel
def t134734 : CertTree := (.conflictDup 6 8 8 10)
theorem t134734_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,11,10,6,2] [] [] t134734 = true := by
  decide +kernel
def t134733 : CertTree := (.conflictDup 3 5 8 11)
theorem t134733_ok : checkTreeNode 12 85 12 [1,3,0,7,11,9,5,0,10,6,2] [] [] t134733 = true := by
  decide +kernel
def t134732 : CertTree := (.conflictDup 2 4 8 11)
theorem t134732_ok : checkTreeNode 12 85 12 [1,3,11,7,0,9,5,0,10,6,2] [] [] t134732 = true := by
  decide +kernel
def t134731 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134731_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,0,10,6,2] [11] [] t134731 = true := by
  decide +kernel
def t134730 : CertTree := (.branch false t169988 [(2,t169989),(4,t169990)])
theorem t134730_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,10,11,6,2] [] [] t134730 = true := by
  dsimp only [t134730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169988_ok,t169989_ok,t169990_ok]
  decide +kernel
def t134729 : CertTree := (.branch false t169985 [(2,t169986),(8,t169987)])
theorem t134729_ok : checkTreeNode 12 85 12 [1,3,0,7,11,9,5,10,0,6,2] [] [] t134729 = true := by
  dsimp only [t134729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169985_ok,t169986_ok,t169987_ok]
  decide +kernel
def t134728 : CertTree := (.conflictDup 0 3 6 8)
theorem t134728_ok : checkTreeNode 12 85 12 [1,3,11,7,0,9,5,10,0,6,2] [] [] t134728 = true := by
  decide +kernel
def t134727 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134727_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,5,10,0,6,2] [11] [] t134727 = true := by
  decide +kernel
def t134726 : CertTree := (.conflictDup 4 6 8 11)
theorem t134726_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,5,0,11,6,2] [] [] t134726 = true := by
  decide +kernel
def t134725 : CertTree := (.branch false t169982 [(2,t169983),(8,t169984)])
theorem t134725_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,5,11,0,6,2] [] [] t134725 = true := by
  dsimp only [t134725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169982_ok,t169983_ok,t169984_ok]
  decide +kernel
def t134724 : CertTree := (.conflictDup 1 3 5 7)
theorem t134724_ok : checkTreeNode 12 85 12 [1,3,11,7,10,9,5,0,0,6,2] [] [] t134724 = true := by
  decide +kernel
def t134723 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134723_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,5,0,0,6,2] [11] [] t134723 = true := by
  decide +kernel
def t134722 : CertTree := (.branch false t169979 [(2,t169980),(5,t169981)])
theorem t134722_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,5,10,11,6,2] [] [] t134722 = true := by
  dsimp only [t134722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169979_ok,t169980_ok,t169981_ok]
  decide +kernel
def t134721 : CertTree := (.conflictDup 3 5 5 7)
theorem t134721_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,5,10,0,6,2] [] [] t134721 = true := by
  decide +kernel
def t134720 : CertTree := (.conflictDup 0 3 6 8)
theorem t134720_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,5,10,0,6,2] [] [] t134720 = true := by
  decide +kernel
def t134719 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134719_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,5,10,0,6,2] [11] [] t134719 = true := by
  decide +kernel
def t134718 : CertTree := (.conflictDup 4 6 8 11)
theorem t134718_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,5,0,11,6,2] [] [] t134718 = true := by
  decide +kernel
def t134717 : CertTree := (.conflictDup 3 5 6 8)
theorem t134717_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,5,11,0,6,2] [] [] t134717 = true := by
  decide +kernel
def t134716 : CertTree := (.conflictDup 0 3 5 7)
theorem t134716_ok : checkTreeNode 12 85 12 [1,3,11,7,9,10,5,0,0,6,2] [] [] t134716 = true := by
  decide +kernel
def t134715 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134715_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,5,0,0,6,2] [11] [] t134715 = true := by
  decide +kernel
def t134714 : CertTree := (.conflictDup 2 4 8 10)
theorem t134714_ok : checkTreeNode 12 85 12 [1,3,10,7,9,0,5,0,11,6,2] [] [] t134714 = true := by
  decide +kernel
def t134713 : CertTree := (.conflictDup 3 5 6 8)
theorem t134713_ok : checkTreeNode 12 85 12 [1,3,10,7,9,0,5,11,0,6,2] [] [] t134713 = true := by
  decide +kernel
def t134712 : CertTree := (.conflictDup 3 5 5 7)
theorem t134712_ok : checkTreeNode 12 85 12 [1,3,10,7,9,11,5,0,0,6,2] [] [] t134712 = true := by
  decide +kernel
def t134711 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t134711_ok : checkTreeNode 12 85 12 [1,3,10,7,9,0,5,0,0,6,2] [11] [] t134711 = true := by
  decide +kernel
def t134653 : CertTree := (.conflictDup 3 5 6 8)
theorem t134653_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,5,11,8,7,2] [] [] t134653 = true := by
  decide +kernel
def t134652 : CertTree := (.conflictDup 4 6 8 11)
theorem t134652_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,5,0,8,7,2] [] [] t134652 = true := by
  decide +kernel
def t134651 : CertTree := (.conflictDup 0 3 8 10)
theorem t134651_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,5,0,8,7,2] [] [] t134651 = true := by
  decide +kernel
def t134650 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134650_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,5,0,8,7,2] [11] [] t134650 = true := by
  decide +kernel
def t134649 : CertTree := (.branch false t169831 [(3,t169832),(5,t169833)])
theorem t134649_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,5,11,8,7,2] [] [] t134649 = true := by
  dsimp only [t134649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169831_ok,t169832_ok,t169833_ok]
  decide +kernel
def t134648 : CertTree := (.conflictDup 4 6 8 11)
theorem t134648_ok : checkTreeNode 12 85 12 [1,3,10,0,6,11,5,0,8,7,2] [] [] t134648 = true := by
  decide +kernel
def t134647 : CertTree := (.conflictDup 3 5 8 11)
theorem t134647_ok : checkTreeNode 12 85 12 [1,3,10,11,6,0,5,0,8,7,2] [] [] t134647 = true := by
  decide +kernel
def t134646 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t134646_ok : checkTreeNode 12 85 12 [1,3,10,0,6,0,5,0,8,7,2] [11] [] t134646 = true := by
  decide +kernel
def t134645 : CertTree := (.conflictDup 4 6 8 10)
theorem t134645_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,5,8,10,7,2] [] [] t134645 = true := by
  decide +kernel
def t134644 : CertTree := (.conflictDup 3 5 8 10)
theorem t134644_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,5,8,10,7,2] [] [] t134644 = true := by
  decide +kernel
def t134643 : CertTree := (.branch false t169828 [(3,t169829),(5,t169830)])
theorem t134643_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,5,8,10,7,2] [] [] t134643 = true := by
  dsimp only [t134643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169828_ok,t169829_ok,t169830_ok]
  decide +kernel
def t134642 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134642_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,5,8,10,7,2] [11] [] t134642 = true := by
  decide +kernel
def t134641 : CertTree := (.branch false t169825 [(2,t169826),(3,t169827)])
theorem t134641_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,5,8,11,7,2] [] [] t134641 = true := by
  dsimp only [t134641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169825_ok,t169826_ok,t169827_ok]
  decide +kernel
def t134640 : CertTree := (.branch false t169822 [(2,t169823),(8,t169824)])
theorem t134640_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,5,8,0,7,2] [] [] t134640 = true := by
  dsimp only [t134640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169822_ok,t169823_ok,t169824_ok]
  decide +kernel
def t134639 : CertTree := (.conflictDup 0 3 5 7)
theorem t134639_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,5,8,0,7,2] [] [] t134639 = true := by
  decide +kernel
def t134638 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134638_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,5,8,0,7,2] [11] [] t134638 = true := by
  decide +kernel
def t134637 : CertTree := (.branch false t169819 [(2,t169820),(5,t169821)])
theorem t134637_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,5,8,11,7,2] [] [] t134637 = true := by
  dsimp only [t134637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169819_ok,t169820_ok,t169821_ok]
  decide +kernel
def t134636 : CertTree := (.conflictDup 3 5 5 7)
theorem t134636_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,5,8,0,7,2] [] [] t134636 = true := by
  decide +kernel
def t134635 : CertTree := (.branch false t169816 [(5,t169817),(8,t169818)])
theorem t134635_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,5,8,0,7,2] [] [] t134635 = true := by
  dsimp only [t134635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169816_ok,t169817_ok,t169818_ok]
  decide +kernel
def t134634 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134634_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,5,8,0,7,2] [11] [] t134634 = true := by
  decide +kernel
def t134633 : CertTree := (.branch false t169813 [(2,t169814),(3,t169815)])
theorem t134633_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,5,10,11,7,2] [] [] t134633 = true := by
  dsimp only [t134633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169813_ok,t169814_ok,t169815_ok]
  decide +kernel
def t134632 : CertTree := (.branch false t169810 [(2,t169811),(8,t169812)])
theorem t134632_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,5,10,0,7,2] [] [] t134632 = true := by
  dsimp only [t134632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169810_ok,t169811_ok,t169812_ok]
  decide +kernel
def t134631 : CertTree := (.conflictDup 0 3 6 8)
theorem t134631_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,5,10,0,7,2] [] [] t134631 = true := by
  decide +kernel
def t134630 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134630_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,5,10,0,7,2] [11] [] t134630 = true := by
  decide +kernel
def t134629 : CertTree := (.branch false t169807 [(2,t169808),(7,t169809)])
theorem t134629_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,5,0,11,7,2] [] [] t134629 = true := by
  dsimp only [t134629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169807_ok,t169808_ok,t169809_ok]
  decide +kernel
def t134628 : CertTree := (.conflictDup 3 5 6 8)
theorem t134628_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,5,11,0,7,2] [] [] t134628 = true := by
  decide +kernel
def t134627 : CertTree := (.conflictDup 1 3 4 6)
theorem t134627_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,5,0,0,7,2] [] [] t134627 = true := by
  decide +kernel
def t134626 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134626_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,5,0,0,7,2] [11] [] t134626 = true := by
  decide +kernel
def t134625 : CertTree := (.branch false t169804 [(2,t169805),(5,t169806)])
theorem t134625_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,11,10,7,2] [] [] t134625 = true := by
  dsimp only [t134625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169804_ok,t169805_ok,t169806_ok]
  decide +kernel
def t134624 : CertTree := (.conflictDup 4 6 8 10)
theorem t134624_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,5,0,10,7,2] [] [] t134624 = true := by
  decide +kernel
def t134623 : CertTree := (.conflictDup 2 4 8 11)
theorem t134623_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,5,0,10,7,2] [] [] t134623 = true := by
  decide +kernel
def t134622 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134622_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,0,10,7,2] [11] [] t134622 = true := by
  decide +kernel
def t134621 : CertTree := (.branch false t169801 [(2,t169802),(5,t169803)])
theorem t134621_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,10,11,7,2] [] [] t134621 = true := by
  dsimp only [t134621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169801_ok,t169802_ok,t169803_ok]
  decide +kernel
def t134620 : CertTree := (.branch false t169798 [(2,t169799),(8,t169800)])
theorem t134620_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,5,10,0,7,2] [] [] t134620 = true := by
  dsimp only [t134620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169798_ok,t169799_ok,t169800_ok]
  decide +kernel
def t134619 : CertTree := (.conflictDup 0 3 6 8)
theorem t134619_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,5,10,0,7,2] [] [] t134619 = true := by
  decide +kernel
def t134618 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134618_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,10,0,7,2] [11] [] t134618 = true := by
  decide +kernel
def t134617 : CertTree := (.branch false t169795 [(2,t169796),(7,t169797)])
theorem t134617_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,5,0,11,7,2] [] [] t134617 = true := by
  dsimp only [t134617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169795_ok,t169796_ok,t169797_ok]
  decide +kernel
def t134616 : CertTree := (.conflictDup 4 6 6 8)
theorem t134616_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,5,11,0,7,2] [] [] t134616 = true := by
  decide +kernel
def t134615 : CertTree := (.conflictDup 0 3 5 7)
theorem t134615_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,5,0,0,7,2] [] [] t134615 = true := by
  decide +kernel
def t134614 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134614_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,5,0,0,7,2] [11] [] t134614 = true := by
  decide +kernel
def t134613 : CertTree := (.advance 0 3 t169794)
theorem t134613_ok : checkTreeNode 12 85 12 [1,3,8,0,6,0,5,0,10,7,2] [] [] t134613 = true := by
  dsimp only [t134613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169794_ok]
  decide +kernel
def t96596 : CertTree := (.conflictDup 6 8 8 10)
theorem t96596_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,10,9,6,2] [] [] t96596 = true := by
  decide +kernel
def t96595 : CertTree := (.conflictDup 4 6 8 11)
theorem t96595_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,5,0,9,6,2] [] [] t96595 = true := by
  decide +kernel
def t96594 : CertTree := (.conflictDup 3 5 8 11)
theorem t96594_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,5,0,9,6,2] [] [] t96594 = true := by
  decide +kernel
def t96593 : CertTree := (.branch false t134795 [(3,t134796),(5,t134797),(7,t134798)])
theorem t96593_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,5,0,9,6,2] [] [] t96593 = true := by
  dsimp only [t96593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134795_ok,t134796_ok,t134797_ok,t134798_ok]
  decide +kernel
def t96592 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t96592_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,0,9,6,2] [10] [] t96592 = true := by
  decide +kernel
def t96591 : CertTree := (.branch false t134791 [(2,t134792),(3,t134793),(5,t134794)])
theorem t96591_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,9,10,6,2] [] [] t96591 = true := by
  dsimp only [t96591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134791_ok,t134792_ok,t134793_ok,t134794_ok]
  decide +kernel
def t96590 : CertTree := (.branch false t134787 [(2,t134788),(3,t134789),(8,t134790)])
theorem t96590_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,5,9,0,6,2] [] [] t96590 = true := by
  dsimp only [t96590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134787_ok,t134788_ok,t134789_ok,t134790_ok]
  decide +kernel
def t96589 : CertTree := (.branch false t134783 [(2,t134784),(5,t134785),(8,t134786)])
theorem t96589_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,5,9,0,6,2] [] [] t96589 = true := by
  dsimp only [t96589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134783_ok,t134784_ok,t134785_ok,t134786_ok]
  decide +kernel
def t96588 : CertTree := (.conflictDup 0 3 6 8)
theorem t96588_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,5,9,0,6,2] [] [] t96588 = true := by
  decide +kernel
def t96587 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96587_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,5,9,0,6,2] [10] [] t96587 = true := by
  decide +kernel
def t96586 : CertTree := (.conflictDup 4 6 8 10)
theorem t96586_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,5,0,10,6,2] [] [] t96586 = true := by
  decide +kernel
def t96585 : CertTree := (.branch false t134779 [(2,t134780),(3,t134781),(8,t134782)])
theorem t96585_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,5,10,0,6,2] [] [] t96585 = true := by
  dsimp only [t96585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134779_ok,t134780_ok,t134781_ok,t134782_ok]
  decide +kernel
def t96584 : CertTree := (.branch false t134775 [(2,t134776),(7,t134777),(8,t134778)])
theorem t96584_ok : checkTreeNode 12 85 11 [1,3,0,10,7,9,5,0,0,6,2] [] [] t96584 = true := by
  dsimp only [t96584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134775_ok,t134776_ok,t134777_ok,t134778_ok]
  decide +kernel
def t96583 : CertTree := (.conflictDup 0 3 5 7)
theorem t96583_ok : checkTreeNode 12 85 11 [1,3,10,0,7,9,5,0,0,6,2] [] [] t96583 = true := by
  decide +kernel
def t96582 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96582_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,5,0,0,6,2] [10] [] t96582 = true := by
  decide +kernel
def t96581 : CertTree := (.conflictDup 3 5 8 10)
theorem t96581_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,5,0,10,6,2] [] [] t96581 = true := by
  decide +kernel
def t96580 : CertTree := (.branch false t134771 [(2,t134772),(5,t134773),(8,t134774)])
theorem t96580_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,5,10,0,6,2] [] [] t96580 = true := by
  dsimp only [t96580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134771_ok,t134772_ok,t134773_ok,t134774_ok]
  decide +kernel
def t96579 : CertTree := (.branch false t134767 [(2,t134768),(7,t134769),(8,t134770)])
theorem t96579_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,5,0,0,6,2] [] [] t96579 = true := by
  dsimp only [t96579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134767_ok,t134768_ok,t134769_ok,t134770_ok]
  decide +kernel
def t96578 : CertTree := (.branch false t134763 [(5,t134764),(7,t134765),(8,t134766)])
theorem t96578_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,5,0,0,6,2] [] [] t96578 = true := by
  dsimp only [t96578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134763_ok,t134764_ok,t134765_ok,t134766_ok]
  decide +kernel
def t96577 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96577_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,5,0,0,6,2] [10] [] t96577 = true := by
  decide +kernel
def t96576 : CertTree := (.branch false t134759 [(3,t134760),(5,t134761),(7,t134762)])
theorem t96576_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,5,0,10,6,2] [] [] t96576 = true := by
  dsimp only [t96576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134759_ok,t134760_ok,t134761_ok,t134762_ok]
  decide +kernel
def t96575 : CertTree := (.branch false t134755 [(3,t134756),(5,t134757),(8,t134758)])
theorem t96575_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,5,10,0,6,2] [] [] t96575 = true := by
  dsimp only [t96575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134755_ok,t134756_ok,t134757_ok,t134758_ok]
  decide +kernel
def t96574 : CertTree := (.branch false t134751 [(3,t134752),(7,t134753),(8,t134754)])
theorem t96574_ok : checkTreeNode 12 85 11 [1,3,9,0,7,10,5,0,0,6,2] [] [] t96574 = true := by
  dsimp only [t96574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134751_ok,t134752_ok,t134753_ok,t134754_ok]
  decide +kernel
def t96573 : CertTree := (.branch false t134747 [(5,t134748),(7,t134749),(8,t134750)])
theorem t96573_ok : checkTreeNode 12 85 11 [1,3,9,10,7,0,5,0,0,6,2] [] [] t96573 = true := by
  dsimp only [t96573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134747_ok,t134748_ok,t134749_ok,t134750_ok]
  decide +kernel
def t96572 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t96572_ok : checkTreeNode 12 85 11 [1,3,9,0,7,0,5,0,0,6,2] [10] [] t96572 = true := by
  decide +kernel
def t96571 : CertTree := (.conflictDup 6 8 8 10)
theorem t96571_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,10,9,6,2] [] [] t96571 = true := by
  decide +kernel
def t96570 : CertTree := (.conflictDup 5 7 8 10)
theorem t96570_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,5,0,9,6,2] [] [] t96570 = true := by
  decide +kernel
def t96569 : CertTree := (.conflictDup 3 5 8 11)
theorem t96569_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,5,0,9,6,2] [] [] t96569 = true := by
  decide +kernel
def t96568 : CertTree := (.conflictDup 2 4 8 11)
theorem t96568_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,5,0,9,6,2] [] [] t96568 = true := by
  decide +kernel
def t96567 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t96567_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,0,9,6,2] [10] [] t96567 = true := by
  decide +kernel
def t96566 : CertTree := (.branch false t134743 [(2,t134744),(4,t134745),(5,t134746)])
theorem t96566_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,9,10,6,2] [] [] t96566 = true := by
  dsimp only [t96566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134743_ok,t134744_ok,t134745_ok,t134746_ok]
  decide +kernel
def t96565 : CertTree := (.branch false t134739 [(2,t134740),(4,t134741),(8,t134742)])
theorem t96565_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,5,9,0,6,2] [] [] t96565 = true := by
  dsimp only [t96565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134739_ok,t134740_ok,t134741_ok,t134742_ok]
  decide +kernel
def t96564 : CertTree := (.branch false t134735 [(2,t134736),(5,t134737),(8,t134738)])
theorem t96564_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,5,9,0,6,2] [] [] t96564 = true := by
  dsimp only [t96564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134735_ok,t134736_ok,t134737_ok,t134738_ok]
  decide +kernel
def t96563 : CertTree := (.conflictDup 0 3 6 8)
theorem t96563_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,5,9,0,6,2] [] [] t96563 = true := by
  decide +kernel
def t96562 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96562_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,5,9,0,6,2] [10] [] t96562 = true := by
  decide +kernel
def t96561 : CertTree := (.branch false t134731 [(2,t134732),(4,t134733),(7,t134734)])
theorem t96561_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,5,0,10,6,2] [] [] t96561 = true := by
  dsimp only [t96561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134731_ok,t134732_ok,t134733_ok,t134734_ok]
  decide +kernel
def t96560 : CertTree := (.branch false t134727 [(2,t134728),(4,t134729),(8,t134730)])
theorem t96560_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,5,10,0,6,2] [] [] t96560 = true := by
  dsimp only [t96560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134727_ok,t134728_ok,t134729_ok,t134730_ok]
  decide +kernel
def t96559 : CertTree := (.branch false t134723 [(2,t134724),(7,t134725),(8,t134726)])
theorem t96559_ok : checkTreeNode 12 85 11 [1,3,0,7,10,9,5,0,0,6,2] [] [] t96559 = true := by
  dsimp only [t96559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134723_ok,t134724_ok,t134725_ok,t134726_ok]
  decide +kernel
def t96558 : CertTree := (.conflictDup 0 3 5 7)
theorem t96558_ok : checkTreeNode 12 85 11 [1,3,10,7,0,9,5,0,0,6,2] [] [] t96558 = true := by
  decide +kernel
def t96557 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96557_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,5,0,0,6,2] [10] [] t96557 = true := by
  decide +kernel
def t96556 : CertTree := (.conflictDup 3 5 8 10)
theorem t96556_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,5,0,10,6,2] [] [] t96556 = true := by
  decide +kernel
def t96555 : CertTree := (.branch false t134719 [(2,t134720),(5,t134721),(8,t134722)])
theorem t96555_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,5,10,0,6,2] [] [] t96555 = true := by
  dsimp only [t96555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134719_ok,t134720_ok,t134721_ok,t134722_ok]
  decide +kernel
def t96554 : CertTree := (.branch false t134715 [(2,t134716),(7,t134717),(8,t134718)])
theorem t96554_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,5,0,0,6,2] [] [] t96554 = true := by
  dsimp only [t96554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134715_ok,t134716_ok,t134717_ok,t134718_ok]
  decide +kernel
def t96553 : CertTree := (.branch false t134711 [(5,t134712),(7,t134713),(8,t134714)])
theorem t96553_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,5,0,0,6,2] [] [] t96553 = true := by
  dsimp only [t96553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134711_ok,t134712_ok,t134713_ok,t134714_ok]
  decide +kernel
def t96552 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96552_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,5,0,0,6,2] [10] [] t96552 = true := by
  decide +kernel
def t96385 : CertTree := (.conflictDup 6 8 8 10)
theorem t96385_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,10,8,7,2] [] [] t96385 = true := by
  decide +kernel
def t96384 : CertTree := (.conflictDup 5 7 8 10)
theorem t96384_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,5,0,8,7,2] [] [] t96384 = true := by
  decide +kernel
def t96383 : CertTree := (.branch false t134650 [(2,t134651),(5,t134652),(7,t134653)])
theorem t96383_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,5,0,8,7,2] [] [] t96383 = true := by
  dsimp only [t96383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134650_ok,t134651_ok,t134652_ok,t134653_ok]
  decide +kernel
def t96382 : CertTree := (.branch false t134646 [(3,t134647),(5,t134648),(7,t134649)])
theorem t96382_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,5,0,8,7,2] [] [] t96382 = true := by
  dsimp only [t96382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134646_ok,t134647_ok,t134648_ok,t134649_ok]
  decide +kernel
def t96381 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t96381_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,0,8,7,2] [10] [] t96381 = true := by
  decide +kernel
def t96380 : CertTree := (.branch false t134642 [(2,t134643),(3,t134644),(5,t134645)])
theorem t96380_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,8,10,7,2] [] [] t96380 = true := by
  dsimp only [t96380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134642_ok,t134643_ok,t134644_ok,t134645_ok]
  decide +kernel
def t96379 : CertTree := (.branch false t134638 [(2,t134639),(3,t134640),(8,t134641)])
theorem t96379_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,5,8,0,7,2] [] [] t96379 = true := by
  dsimp only [t96379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134638_ok,t134639_ok,t134640_ok,t134641_ok]
  decide +kernel
def t96378 : CertTree := (.branch false t134634 [(2,t134635),(5,t134636),(8,t134637)])
theorem t96378_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,5,8,0,7,2] [] [] t96378 = true := by
  dsimp only [t96378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134634_ok,t134635_ok,t134636_ok,t134637_ok]
  decide +kernel
def t96377 : CertTree := (.conflictDup 1 3 6 8)
theorem t96377_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,5,8,0,7,2] [] [] t96377 = true := by
  decide +kernel
def t96376 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96376_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,8,0,7,2] [10] [] t96376 = true := by
  decide +kernel
def t96375 : CertTree := (.conflictDup 4 7 8 11)
theorem t96375_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,0,10,7,2] [] [] t96375 = true := by
  decide +kernel
def t96374 : CertTree := (.branch false t134630 [(2,t134631),(3,t134632),(8,t134633)])
theorem t96374_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,10,0,7,2] [] [] t96374 = true := by
  dsimp only [t96374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134630_ok,t134631_ok,t134632_ok,t134633_ok]
  decide +kernel
def t96373 : CertTree := (.branch false t134626 [(2,t134627),(7,t134628),(8,t134629)])
theorem t96373_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,5,0,0,7,2] [] [] t96373 = true := by
  dsimp only [t96373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134626_ok,t134627_ok,t134628_ok,t134629_ok]
  decide +kernel
def t96372 : CertTree := (.conflictDup 1 3 5 7)
theorem t96372_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,5,0,0,7,2] [] [] t96372 = true := by
  decide +kernel
def t96371 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96371_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,0,0,7,2] [10] [] t96371 = true := by
  decide +kernel
def t96370 : CertTree := (.branch false t134622 [(2,t134623),(5,t134624),(7,t134625)])
theorem t96370_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,0,10,7,2] [] [] t96370 = true := by
  dsimp only [t96370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134622_ok,t134623_ok,t134624_ok,t134625_ok]
  decide +kernel
def t96369 : CertTree := (.branch false t134618 [(2,t134619),(5,t134620),(8,t134621)])
theorem t96369_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,10,0,7,2] [] [] t96369 = true := by
  dsimp only [t96369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134618_ok,t134619_ok,t134620_ok,t134621_ok]
  decide +kernel
def t96368 : CertTree := (.branch false t134614 [(2,t134615),(7,t134616),(8,t134617)])
theorem t96368_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,5,0,0,7,2] [] [] t96368 = true := by
  dsimp only [t96368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134614_ok,t134615_ok,t134616_ok,t134617_ok]
  decide +kernel
def t96367 : CertTree := (.conflictDup 0 3 3 5)
theorem t96367_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,5,0,0,7,2] [] [] t96367 = true := by
  decide +kernel
def t96366 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96366_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,0,0,7,2] [10] [] t96366 = true := by
  decide +kernel
def t96365 : CertTree := (.advance 1 3 t134613)
theorem t96365_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,5,0,10,7,2] [] [] t96365 = true := by
  dsimp only [t96365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134613_ok]
  decide +kernel
def t96364 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t96364_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,5,10,0,7,2] [] [] t96364 = true := by
  decide +kernel
def t96363 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t96363_ok : checkTreeNode 12 85 11 [1,3,8,0,6,10,5,0,0,7,2] [] [] t96363 = true := by
  decide +kernel
def t96362 : CertTree := (.dual 4 [(1,p 0x5d321071e398a),(1,p 0x4210)] [])
theorem t96362_ok : checkTreeNode 12 85 11 [1,3,8,10,6,0,5,0,0,7,2] [] [] t96362 = true := by
  decide +kernel
def t96361 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t96361_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,5,0,0,7,2] [10] [] t96361 = true := by
  decide +kernel
def t59135 : CertTree := (.branch false t96592 [(2,t96593),(3,t96594),(5,t96595),(7,t96596)])
theorem t59135_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,0,9,6,2] [] [] t59135 = true := by
  dsimp only [t59135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96592_ok,t96593_ok,t96594_ok,t96595_ok,t96596_ok]
  decide +kernel
def t59134 : CertTree := (.branch false t96587 [(2,t96588),(3,t96589),(5,t96590),(8,t96591)])
theorem t59134_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,9,0,6,2] [] [] t59134 = true := by
  dsimp only [t59134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96587_ok,t96588_ok,t96589_ok,t96590_ok,t96591_ok]
  decide +kernel
def t59133 : CertTree := (.branch false t96582 [(2,t96583),(3,t96584),(7,t96585),(8,t96586)])
theorem t59133_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,5,0,0,6,2] [] [] t59133 = true := by
  dsimp only [t59133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96582_ok,t96583_ok,t96584_ok,t96585_ok,t96586_ok]
  decide +kernel
def t59132 : CertTree := (.branch false t96577 [(2,t96578),(5,t96579),(7,t96580),(8,t96581)])
theorem t59132_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,5,0,0,6,2] [] [] t59132 = true := by
  dsimp only [t59132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96577_ok,t96578_ok,t96579_ok,t96580_ok,t96581_ok]
  decide +kernel
def t59131 : CertTree := (.branch false t96572 [(3,t96573),(5,t96574),(7,t96575),(8,t96576)])
theorem t59131_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,5,0,0,6,2] [] [] t59131 = true := by
  dsimp only [t59131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96572_ok,t96573_ok,t96574_ok,t96575_ok,t96576_ok]
  decide +kernel
def t59130 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t59130_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,5,0,0,6,2] [9] [] t59130 = true := by
  decide +kernel
def t59129 : CertTree := (.branch false t96567 [(2,t96568),(4,t96569),(5,t96570),(7,t96571)])
theorem t59129_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,0,9,6,2] [] [] t59129 = true := by
  dsimp only [t59129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96567_ok,t96568_ok,t96569_ok,t96570_ok,t96571_ok]
  decide +kernel
def t59128 : CertTree := (.branch false t96562 [(2,t96563),(4,t96564),(5,t96565),(8,t96566)])
theorem t59128_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,9,0,6,2] [] [] t59128 = true := by
  dsimp only [t59128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96562_ok,t96563_ok,t96564_ok,t96565_ok,t96566_ok]
  decide +kernel
def t59127 : CertTree := (.branch false t96557 [(2,t96558),(4,t96559),(7,t96560),(8,t96561)])
theorem t59127_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,5,0,0,6,2] [] [] t59127 = true := by
  dsimp only [t59127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96557_ok,t96558_ok,t96559_ok,t96560_ok,t96561_ok]
  decide +kernel
def t59126 : CertTree := (.branch false t96552 [(2,t96553),(5,t96554),(7,t96555),(8,t96556)])
theorem t59126_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,5,0,0,6,2] [] [] t59126 = true := by
  dsimp only [t59126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96552_ok,t96553_ok,t96554_ok,t96555_ok,t96556_ok]
  decide +kernel
def t59125 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t59125_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,5,0,0,6,2] [] [] t59125 = true := by
  decide +kernel
def t59124 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t59124_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,5,0,0,6,2] [9] [] t59124 = true := by
  decide +kernel
def t58929 : CertTree := (.branch false t96381 [(2,t96382),(3,t96383),(5,t96384),(7,t96385)])
theorem t58929_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,0,8,7,2] [] [] t58929 = true := by
  dsimp only [t58929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96381_ok,t96382_ok,t96383_ok,t96384_ok,t96385_ok]
  decide +kernel
def t58928 : CertTree := (.branch false t96376 [(2,t96377),(3,t96378),(5,t96379),(8,t96380)])
theorem t58928_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,8,0,7,2] [] [] t58928 = true := by
  dsimp only [t58928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96376_ok,t96377_ok,t96378_ok,t96379_ok,t96380_ok]
  decide +kernel
def t58927 : CertTree := (.branch false t96371 [(2,t96372),(3,t96373),(7,t96374),(8,t96375)])
theorem t58927_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,0,0,7,2] [] [] t58927 = true := by
  dsimp only [t58927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96371_ok,t96372_ok,t96373_ok,t96374_ok,t96375_ok]
  decide +kernel
def t58926 : CertTree := (.branch false t96366 [(2,t96367),(5,t96368),(7,t96369),(8,t96370)])
theorem t58926_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,0,0,7,2] [] [] t58926 = true := by
  dsimp only [t58926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96366_ok,t96367_ok,t96368_ok,t96369_ok,t96370_ok]
  decide +kernel
def t58925 : CertTree := (.branch false t96361 [(3,t96362),(5,t96363),(7,t96364),(8,t96365)])
theorem t58925_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,5,0,0,7,2] [] [] t58925 = true := by
  dsimp only [t58925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96361_ok,t96362_ok,t96363_ok,t96364_ok,t96365_ok]
  decide +kernel
def t31335 : CertTree := (.branch false t59130 [(2,t59131),(3,t59132),(5,t59133),(7,t59134),(8,t59135)])
theorem t31335_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,5,0,0,6,2] [] [] t31335 = true := by
  dsimp only [t31335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59130_ok,t59131_ok,t59132_ok,t59133_ok,t59134_ok,t59135_ok]
  decide +kernel
def t31334 : CertTree := (.branch false t59124 [(2,t59125),(4,t59126),(5,t59127),(7,t59128),(8,t59129)])
theorem t31334_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,5,0,0,6,2] [] [] t31334 = true := by
  dsimp only [t31334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59124_ok,t59125_ok,t59126_ok,t59127_ok,t59128_ok,t59129_ok]
  decide +kernel
def t31249 : CertTree := (.advance 9 11 t58929)
theorem t31249_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,0,8,7,2] [] [] t31249 = true := by
  dsimp only [t31249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58929_ok]
  decide +kernel
def t31248 : CertTree := (.advance 9 11 t58928)
theorem t31248_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,8,0,7,2] [] [] t31248 = true := by
  dsimp only [t31248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58928_ok]
  decide +kernel
def t31247 : CertTree := (.advance 9 11 t58927)
theorem t31247_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,5,0,0,7,2] [] [] t31247 = true := by
  dsimp only [t31247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58927_ok]
  decide +kernel
def t31246 : CertTree := (.advance 9 11 t58926)
theorem t31246_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,5,0,0,7,2] [] [] t31246 = true := by
  dsimp only [t31246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58926_ok]
  decide +kernel
def t31245 : CertTree := (.advance 9 11 t58925)
theorem t31245_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,5,0,0,7,2] [] [] t31245 = true := by
  dsimp only [t31245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58925_ok]
  decide +kernel
def t31244 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t31244_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,0,0,7,2] [8] [] t31244 = true := by
  decide +kernel
def t15620 : CertTree := (.advance 9 11 t31335)
theorem t15620_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,5,0,0,6,2] [] [] t15620 = true := by
  dsimp only [t15620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31335_ok]
  decide +kernel
def t15619 : CertTree := (.advance 9 11 t31334)
theorem t15619_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,5,0,0,6,2] [] [] t15619 = true := by
  dsimp only [t15619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31334_ok]
  decide +kernel
def t15618 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t15618_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,5,0,0,6,2] [] [] t15618 = true := by
  decide +kernel
def t15617 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t15617_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,5,0,0,6,2] [7] [] t15617 = true := by
  decide +kernel
def t15595 : CertTree := (.branch false t31244 [(2,t31245),(3,t31246),(5,t31247),(7,t31248),(8,t31249)])
theorem t15595_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,0,0,7,2] [] [] t15595 = true := by
  dsimp only [t15595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31244_ok,t31245_ok,t31246_ok,t31247_ok,t31248_ok,t31249_ok]
  decide +kernel
end Pure12L85
