import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210466 : CertTree := (.conflictDup 3 7 7 9)
theorem t210466_ok : checkTreeNode 12 85 17 [1,3,0,8,6,7,5,10,16,9,2] [] [] t210466 = true := by
  decide +kernel
def t210465 : CertTree := (.conflictDup 0 4 4 8)
theorem t210465_ok : checkTreeNode 12 85 17 [1,3,16,8,6,7,5,10,0,9,2] [] [] t210465 = true := by
  decide +kernel
def t210464 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210464_ok : checkTreeNode 12 85 17 [1,3,0,8,6,7,5,10,0,9,2] [16] [] t210464 = true := by
  decide +kernel
def t210463 : CertTree := (.conflictDup 1 3 8 10)
theorem t210463_ok : checkTreeNode 12 85 17 [1,3,16,7,6,9,5,12,11,8,2] [] [] t210463 = true := by
  decide +kernel
def t210462 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210462_ok : checkTreeNode 12 85 17 [1,3,0,7,6,9,5,12,11,8,2] [16] [] t210462 = true := by
  decide +kernel
def t209005 : CertTree := (.conflictDup 4 8 8 11)
theorem t209005_ok : checkTreeNode 12 85 16 [1,3,0,10,6,8,5,7,15,9,2] [] [] t209005 = true := by
  decide +kernel
def t209004 : CertTree := (.conflictDup 0 3 4 7)
theorem t209004_ok : checkTreeNode 12 85 16 [1,3,15,10,6,8,5,7,0,9,2] [] [] t209004 = true := by
  decide +kernel
def t209003 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209003_ok : checkTreeNode 12 85 16 [1,3,0,10,6,8,5,7,0,9,2] [15] [] t209003 = true := by
  decide +kernel
def t209002 : CertTree := (.conflictDup 3 6 7 9)
theorem t209002_ok : checkTreeNode 12 85 16 [1,3,0,11,6,7,5,9,15,8,2] [] [] t209002 = true := by
  decide +kernel
def t209001 : CertTree := (.conflictDup 1 3 4 7)
theorem t209001_ok : checkTreeNode 12 85 16 [1,3,15,11,6,7,5,9,0,8,2] [] [] t209001 = true := by
  decide +kernel
def t209000 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209000_ok : checkTreeNode 12 85 16 [1,3,0,11,6,7,5,9,0,8,2] [15] [] t209000 = true := by
  decide +kernel
def t208999 : CertTree := (.branch false t210464 [(2,t210465),(8,t210466)])
theorem t208999_ok : checkTreeNode 12 85 16 [1,3,0,8,6,7,5,10,0,9,2] [] [] t208999 = true := by
  dsimp only [t208999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210464_ok,t210465_ok,t210466_ok]
  decide +kernel
def t208998 : CertTree := (.branch false t210462 [(2,t210463)])
theorem t208998_ok : checkTreeNode 12 85 16 [1,3,0,7,6,9,5,12,11,8,2] [] [] t208998 = true := by
  dsimp only [t208998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210462_ok,t210463_ok]
  decide +kernel
def t204332 : CertTree := (.branch false t209003 [(2,t209004),(8,t209005)])
theorem t204332_ok : checkTreeNode 12 85 15 [1,3,0,10,6,8,5,7,0,9,2] [] [] t204332 = true := by
  dsimp only [t204332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209003_ok,t209004_ok,t209005_ok]
  decide +kernel
def t204331 : CertTree := (.branch false t209000 [(2,t209001),(8,t209002)])
theorem t204331_ok : checkTreeNode 12 85 15 [1,3,0,11,6,7,5,9,0,8,2] [] [] t204331 = true := by
  dsimp only [t204331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209000_ok,t209001_ok,t209002_ok]
  decide +kernel
def t204330 : CertTree := (.conflictDup 6 8 8 10)
theorem t204330_ok : checkTreeNode 12 85 15 [1,3,0,9,6,7,5,14,11,8,2] [] [] t204330 = true := by
  decide +kernel
def t204329 : CertTree := (.conflictDup 0 3 4 7)
theorem t204329_ok : checkTreeNode 12 85 15 [1,3,14,9,6,7,5,0,11,8,2] [] [] t204329 = true := by
  decide +kernel
def t204328 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204328_ok : checkTreeNode 12 85 15 [1,3,0,9,6,7,5,0,11,8,2] [14] [] t204328 = true := by
  decide +kernel
def t204327 : CertTree := (.conflictDup 3 6 8 10)
theorem t204327_ok : checkTreeNode 12 85 15 [1,3,0,9,6,7,5,11,14,8,2] [] [] t204327 = true := by
  decide +kernel
def t204326 : CertTree := (.conflictDup 2 4 5 8)
theorem t204326_ok : checkTreeNode 12 85 15 [1,3,14,9,6,7,5,11,0,8,2] [] [] t204326 = true := by
  decide +kernel
def t204325 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204325_ok : checkTreeNode 12 85 15 [1,3,0,9,6,7,5,11,0,8,2] [14] [] t204325 = true := by
  decide +kernel
def t204324 : CertTree := (.conflictDup 6 8 8 11)
theorem t204324_ok : checkTreeNode 12 85 15 [1,3,0,10,6,7,5,14,8,9,2] [] [] t204324 = true := by
  decide +kernel
def t204323 : CertTree := (.conflictDup 1 3 8 10)
theorem t204323_ok : checkTreeNode 12 85 15 [1,3,14,10,6,7,5,0,8,9,2] [] [] t204323 = true := by
  decide +kernel
def t204322 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204322_ok : checkTreeNode 12 85 15 [1,3,0,10,6,7,5,0,8,9,2] [14] [] t204322 = true := by
  decide +kernel
def t204321 : CertTree := (.advance 6 8 t208999)
theorem t204321_ok : checkTreeNode 12 85 15 [1,3,0,8,6,7,5,10,0,9,2] [] [] t204321 = true := by
  dsimp only [t204321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208999_ok]
  decide +kernel
def t204320 : CertTree := (.advance 4 6 t208998)
theorem t204320_ok : checkTreeNode 12 85 15 [1,3,0,7,6,9,5,12,11,8,2] [] [] t204320 = true := by
  dsimp only [t204320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208998_ok]
  decide +kernel
def t193030 : CertTree := (.conflictDup 4 6 8 11)
theorem t193030_ok : checkTreeNode 12 85 14 [1,3,11,0,6,13,5,7,9,8,2] [] [] t193030 = true := by
  decide +kernel
def t193029 : CertTree := (.conflictDup 3 5 8 11)
theorem t193029_ok : checkTreeNode 12 85 14 [1,3,11,13,6,0,5,7,9,8,2] [] [] t193029 = true := by
  decide +kernel
def t193028 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t193028_ok : checkTreeNode 12 85 14 [1,3,11,0,6,0,5,7,9,8,2] [13] [] t193028 = true := by
  decide +kernel
def t193027 : CertTree := (.conflictDup 5 8 8 10)
theorem t193027_ok : checkTreeNode 12 85 14 [1,3,0,11,6,9,5,7,13,8,2] [] [] t193027 = true := by
  decide +kernel
def t193026 : CertTree := (.conflictDup 1 4 4 8)
theorem t193026_ok : checkTreeNode 12 85 14 [1,3,13,11,6,9,5,7,0,8,2] [] [] t193026 = true := by
  decide +kernel
def t193025 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193025_ok : checkTreeNode 12 85 14 [1,3,0,11,6,9,5,7,0,8,2] [13] [] t193025 = true := by
  decide +kernel
def t193024 : CertTree := (.conflictDup 4 6 8 10)
theorem t193024_ok : checkTreeNode 12 85 14 [1,3,0,9,6,13,5,7,11,8,2] [] [] t193024 = true := by
  decide +kernel
def t193023 : CertTree := (.conflictDup 2 5 7 11)
theorem t193023_ok : checkTreeNode 12 85 14 [1,3,13,9,6,0,5,7,11,8,2] [] [] t193023 = true := by
  decide +kernel
def t193022 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193022_ok : checkTreeNode 12 85 14 [1,3,0,9,6,0,5,7,11,8,2] [13] [] t193022 = true := by
  decide +kernel
def t193021 : CertTree := (.conflictDup 5 8 8 11)
theorem t193021_ok : checkTreeNode 12 85 14 [1,3,0,9,6,11,5,7,13,8,2] [] [] t193021 = true := by
  decide +kernel
def t193020 : CertTree := (.conflictDup 1 3 5 7)
theorem t193020_ok : checkTreeNode 12 85 14 [1,3,13,9,6,11,5,7,0,8,2] [] [] t193020 = true := by
  decide +kernel
def t193019 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193019_ok : checkTreeNode 12 85 14 [1,3,0,9,6,11,5,7,0,8,2] [13] [] t193019 = true := by
  decide +kernel
def t193018 : CertTree := (.conflictDup 4 6 8 11)
theorem t193018_ok : checkTreeNode 12 85 14 [1,3,0,10,6,13,5,7,8,9,2] [] [] t193018 = true := by
  decide +kernel
def t193017 : CertTree := (.conflictDup 0 3 8 10)
theorem t193017_ok : checkTreeNode 12 85 14 [1,3,13,10,6,0,5,7,8,9,2] [] [] t193017 = true := by
  decide +kernel
def t193016 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193016_ok : checkTreeNode 12 85 14 [1,3,0,10,6,0,5,7,8,9,2] [13] [] t193016 = true := by
  decide +kernel
def t193015 : CertTree := (.advance 4 6 t204332)
theorem t193015_ok : checkTreeNode 12 85 14 [1,3,0,10,6,8,5,7,0,9,2] [] [] t193015 = true := by
  dsimp only [t193015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204332_ok]
  decide +kernel
def t193014 : CertTree := (.conflictDup 4 6 8 10)
theorem t193014_ok : checkTreeNode 12 85 14 [1,3,0,8,6,13,5,7,10,9,2] [] [] t193014 = true := by
  decide +kernel
def t193013 : CertTree := (.conflictDup 2 4 8 11)
theorem t193013_ok : checkTreeNode 12 85 14 [1,3,13,8,6,0,5,7,10,9,2] [] [] t193013 = true := by
  decide +kernel
def t193012 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193012_ok : checkTreeNode 12 85 14 [1,3,0,8,6,0,5,7,10,9,2] [13] [] t193012 = true := by
  decide +kernel
def t193011 : CertTree := (.conflictDup 3 6 8 11)
theorem t193011_ok : checkTreeNode 12 85 14 [1,3,0,8,6,10,5,7,13,9,2] [] [] t193011 = true := by
  decide +kernel
def t193010 : CertTree := (.conflictDup 2 4 4 7)
theorem t193010_ok : checkTreeNode 12 85 14 [1,3,13,8,6,10,5,7,0,9,2] [] [] t193010 = true := by
  decide +kernel
def t193009 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193009_ok : checkTreeNode 12 85 14 [1,3,0,8,6,10,5,7,0,9,2] [13] [] t193009 = true := by
  decide +kernel
def t193008 : CertTree := (.advance 6 8 t204331)
theorem t193008_ok : checkTreeNode 12 85 14 [1,3,0,11,6,7,5,9,0,8,2] [] [] t193008 = true := by
  dsimp only [t193008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204331_ok]
  decide +kernel
def t193007 : CertTree := (.branch false t204328 [(2,t204329),(7,t204330)])
theorem t193007_ok : checkTreeNode 12 85 14 [1,3,0,9,6,7,5,0,11,8,2] [] [] t193007 = true := by
  dsimp only [t193007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204328_ok,t204329_ok,t204330_ok]
  decide +kernel
def t193006 : CertTree := (.branch false t204325 [(2,t204326),(8,t204327)])
theorem t193006_ok : checkTreeNode 12 85 14 [1,3,0,9,6,7,5,11,0,8,2] [] [] t193006 = true := by
  dsimp only [t193006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204325_ok,t204326_ok,t204327_ok]
  decide +kernel
def t193005 : CertTree := (.branch false t204322 [(2,t204323),(7,t204324)])
theorem t193005_ok : checkTreeNode 12 85 14 [1,3,0,10,6,7,5,0,8,9,2] [] [] t193005 = true := by
  dsimp only [t193005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204322_ok,t204323_ok,t204324_ok]
  decide +kernel
def t193004 : CertTree := (.advance 3 5 t204321)
theorem t193004_ok : checkTreeNode 12 85 14 [1,3,0,8,6,7,5,10,0,9,2] [] [] t193004 = true := by
  dsimp only [t193004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204321_ok]
  decide +kernel
def t193003 : CertTree := (.advance 5 7 t204320)
theorem t193003_ok : checkTreeNode 12 85 14 [1,3,0,7,6,9,5,12,11,8,2] [] [] t193003 = true := by
  dsimp only [t193003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204320_ok]
  decide +kernel
def t169793 : CertTree := (.conflictDup 4 6 8 11)
theorem t169793_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,5,10,7,9,2] [] [] t169793 = true := by
  decide +kernel
def t169792 : CertTree := (.conflictDup 0 3 8 10)
theorem t169792_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,5,10,7,9,2] [] [] t169792 = true := by
  decide +kernel
def t169791 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169791_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,5,10,7,9,2] [12] [] t169791 = true := by
  decide +kernel
def t169790 : CertTree := (.branch false t193028 [(3,t193029),(5,t193030)])
theorem t169790_ok : checkTreeNode 12 85 13 [1,3,11,0,6,0,5,7,9,8,2] [] [] t169790 = true := by
  dsimp only [t169790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193028_ok,t193029_ok,t193030_ok]
  decide +kernel
def t169789 : CertTree := (.branch false t193025 [(2,t193026),(8,t193027)])
theorem t169789_ok : checkTreeNode 12 85 13 [1,3,0,11,6,9,5,7,0,8,2] [] [] t169789 = true := by
  dsimp only [t169789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193025_ok,t193026_ok,t193027_ok]
  decide +kernel
def t169788 : CertTree := (.branch false t193022 [(2,t193023),(5,t193024)])
theorem t169788_ok : checkTreeNode 12 85 13 [1,3,0,9,6,0,5,7,11,8,2] [] [] t169788 = true := by
  dsimp only [t169788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193022_ok,t193023_ok,t193024_ok]
  decide +kernel
def t169787 : CertTree := (.branch false t193019 [(2,t193020),(8,t193021)])
theorem t169787_ok : checkTreeNode 12 85 13 [1,3,0,9,6,11,5,7,0,8,2] [] [] t169787 = true := by
  dsimp only [t169787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193019_ok,t193020_ok,t193021_ok]
  decide +kernel
def t169786 : CertTree := (.branch false t193016 [(2,t193017),(5,t193018)])
theorem t169786_ok : checkTreeNode 12 85 13 [1,3,0,10,6,0,5,7,8,9,2] [] [] t169786 = true := by
  dsimp only [t169786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193016_ok,t193017_ok,t193018_ok]
  decide +kernel
def t169785 : CertTree := (.advance 5 7 t193015)
theorem t169785_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,5,7,0,9,2] [] [] t169785 = true := by
  dsimp only [t169785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193015_ok]
  decide +kernel
def t169784 : CertTree := (.branch false t193012 [(2,t193013),(5,t193014)])
theorem t169784_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,5,7,10,9,2] [] [] t169784 = true := by
  dsimp only [t169784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193012_ok,t193013_ok,t193014_ok]
  decide +kernel
def t169783 : CertTree := (.branch false t193009 [(2,t193010),(8,t193011)])
theorem t169783_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,5,7,0,9,2] [] [] t169783 = true := by
  dsimp only [t169783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193009_ok,t193010_ok,t193011_ok]
  decide +kernel
def t169782 : CertTree := (.advance 4 6 t193008)
theorem t169782_ok : checkTreeNode 12 85 13 [1,3,0,11,6,7,5,9,0,8,2] [] [] t169782 = true := by
  dsimp only [t169782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193008_ok]
  decide +kernel
def t169781 : CertTree := (.advance 4 6 t193007)
theorem t169781_ok : checkTreeNode 12 85 13 [1,3,0,9,6,7,5,0,11,8,2] [] [] t169781 = true := by
  dsimp only [t169781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193007_ok]
  decide +kernel
def t169780 : CertTree := (.advance 4 6 t193006)
theorem t169780_ok : checkTreeNode 12 85 13 [1,3,0,9,6,7,5,11,0,8,2] [] [] t169780 = true := by
  dsimp only [t169780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193006_ok]
  decide +kernel
def t169779 : CertTree := (.advance 4 6 t193005)
theorem t169779_ok : checkTreeNode 12 85 13 [1,3,0,10,6,7,5,0,8,9,2] [] [] t169779 = true := by
  dsimp only [t169779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193005_ok]
  decide +kernel
def t169778 : CertTree := (.advance 4 6 t193004)
theorem t169778_ok : checkTreeNode 12 85 13 [1,3,0,8,6,7,5,10,0,9,2] [] [] t169778 = true := by
  dsimp only [t169778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193004_ok]
  decide +kernel
def t169777 : CertTree := (.conflictDup 5 7 8 10)
theorem t169777_ok : checkTreeNode 12 85 13 [1,3,0,7,6,12,5,11,9,8,2] [] [] t169777 = true := by
  decide +kernel
def t169776 : CertTree := (.conflictDup 2 4 8 11)
theorem t169776_ok : checkTreeNode 12 85 13 [1,3,12,7,6,0,5,11,9,8,2] [] [] t169776 = true := by
  decide +kernel
def t169775 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169775_ok : checkTreeNode 12 85 13 [1,3,0,7,6,0,5,11,9,8,2] [12] [] t169775 = true := by
  decide +kernel
def t169774 : CertTree := (.conflictDup 3 7 7 11)
theorem t169774_ok : checkTreeNode 12 85 13 [1,3,0,7,6,12,5,9,11,8,2] [] [] t169774 = true := by
  decide +kernel
def t169773 : CertTree := (.conflictDup 2 4 8 10)
theorem t169773_ok : checkTreeNode 12 85 13 [1,3,12,7,6,0,5,9,11,8,2] [] [] t169773 = true := by
  decide +kernel
def t169772 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169772_ok : checkTreeNode 12 85 13 [1,3,0,7,6,0,5,9,11,8,2] [12] [] t169772 = true := by
  decide +kernel
def t169771 : CertTree := (.conflictDup 4 7 8 11)
theorem t169771_ok : checkTreeNode 12 85 13 [1,3,0,7,6,11,5,9,12,8,2] [] [] t169771 = true := by
  decide +kernel
def t169770 : CertTree := (.conflictDup 2 5 5 8)
theorem t169770_ok : checkTreeNode 12 85 13 [1,3,12,7,6,11,5,9,0,8,2] [] [] t169770 = true := by
  decide +kernel
def t169769 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169769_ok : checkTreeNode 12 85 13 [1,3,0,7,6,11,5,9,0,8,2] [12] [] t169769 = true := by
  decide +kernel
def t169768 : CertTree := (.advance 3 5 t193003)
theorem t169768_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,5,12,11,8,2] [] [] t169768 = true := by
  dsimp only [t169768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193003_ok]
  decide +kernel
def t169767 : CertTree := (.conflictDup 2 4 8 10)
theorem t169767_ok : checkTreeNode 12 85 13 [1,3,12,7,6,9,5,0,11,8,2] [] [] t169767 = true := by
  decide +kernel
def t169766 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169766_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,5,0,11,8,2] [12] [] t169766 = true := by
  decide +kernel
def t169765 : CertTree := (.conflictDup 3 6 8 11)
theorem t169765_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,5,11,12,8,2] [] [] t169765 = true := by
  decide +kernel
def t169764 : CertTree := (.conflictDup 0 3 6 8)
theorem t169764_ok : checkTreeNode 12 85 13 [1,3,12,7,6,9,5,11,0,8,2] [] [] t169764 = true := by
  decide +kernel
def t169763 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169763_ok : checkTreeNode 12 85 13 [1,3,0,7,6,9,5,11,0,8,2] [12] [] t169763 = true := by
  decide +kernel
def t169762 : CertTree := (.conflictDup 5 7 8 10)
theorem t169762_ok : checkTreeNode 12 85 13 [1,3,0,7,6,12,5,10,8,9,2] [] [] t169762 = true := by
  decide +kernel
def t169761 : CertTree := (.conflictDup 2 4 8 11)
theorem t169761_ok : checkTreeNode 12 85 13 [1,3,12,7,6,0,5,10,8,9,2] [] [] t169761 = true := by
  decide +kernel
def t169760 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169760_ok : checkTreeNode 12 85 13 [1,3,0,7,6,0,5,10,8,9,2] [12] [] t169760 = true := by
  decide +kernel
def t169759 : CertTree := (.conflictDup 6 8 8 10)
theorem t169759_ok : checkTreeNode 12 85 13 [1,3,0,7,6,10,5,12,8,9,2] [] [] t169759 = true := by
  decide +kernel
def t169758 : CertTree := (.conflictDup 2 4 8 11)
theorem t169758_ok : checkTreeNode 12 85 13 [1,3,12,7,6,10,5,0,8,9,2] [] [] t169758 = true := by
  decide +kernel
def t169757 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169757_ok : checkTreeNode 12 85 13 [1,3,0,7,6,10,5,0,8,9,2] [12] [] t169757 = true := by
  decide +kernel
def t134612 : CertTree := (.conflictDup 4 6 8 11)
theorem t134612_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,5,9,7,8,2] [] [] t134612 = true := by
  decide +kernel
def t134611 : CertTree := (.conflictDup 3 5 8 11)
theorem t134611_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,5,9,7,8,2] [] [] t134611 = true := by
  decide +kernel
def t134610 : CertTree := (.conflictDup 0 3 8 10)
theorem t134610_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,5,9,7,8,2] [] [] t134610 = true := by
  decide +kernel
def t134609 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134609_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,5,9,7,8,2] [11] [] t134609 = true := by
  decide +kernel
def t134608 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t134608_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,5,11,7,8,2] [] [] t134608 = true := by
  decide +kernel
def t134607 : CertTree := (.conflictDup 4 6 8 11)
theorem t134607_ok : checkTreeNode 12 85 12 [1,3,9,0,6,11,5,0,7,8,2] [] [] t134607 = true := by
  decide +kernel
def t134606 : CertTree := (.conflictDup 3 5 8 11)
theorem t134606_ok : checkTreeNode 12 85 12 [1,3,9,11,6,0,5,0,7,8,2] [] [] t134606 = true := by
  decide +kernel
def t134605 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t134605_ok : checkTreeNode 12 85 12 [1,3,9,0,6,0,5,0,7,8,2] [11] [] t134605 = true := by
  decide +kernel
def t134604 : CertTree := (.branch false t169791 [(2,t169792),(5,t169793)])
theorem t134604_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,10,7,9,2] [] [] t134604 = true := by
  dsimp only [t134604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169791_ok,t169792_ok,t169793_ok]
  decide +kernel
def t134603 : CertTree := (.conflictDup 4 6 8 10)
theorem t134603_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,5,7,9,8,2] [] [] t134603 = true := by
  decide +kernel
def t134602 : CertTree := (.conflictDup 3 5 8 10)
theorem t134602_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,5,7,9,8,2] [] [] t134602 = true := by
  decide +kernel
def t134601 : CertTree := (.advance 6 8 t169790)
theorem t134601_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,5,7,9,8,2] [] [] t134601 = true := by
  dsimp only [t134601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169790_ok]
  decide +kernel
def t134600 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134600_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,5,7,9,8,2] [11] [] t134600 = true := by
  decide +kernel
def t134599 : CertTree := (.conflictDup 5 8 8 11)
theorem t134599_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,5,7,11,8,2] [] [] t134599 = true := by
  decide +kernel
def t134598 : CertTree := (.advance 6 8 t169789)
theorem t134598_ok : checkTreeNode 12 85 12 [1,3,0,11,6,9,5,7,0,8,2] [] [] t134598 = true := by
  dsimp only [t134598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169789_ok]
  decide +kernel
def t134597 : CertTree := (.conflictDup 1 3 5 7)
theorem t134597_ok : checkTreeNode 12 85 12 [1,3,11,0,6,9,5,7,0,8,2] [] [] t134597 = true := by
  decide +kernel
def t134596 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134596_ok : checkTreeNode 12 85 12 [1,3,0,0,6,9,5,7,0,8,2] [11] [] t134596 = true := by
  decide +kernel
def t134595 : CertTree := (.advance 6 8 t169788)
theorem t134595_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,5,7,11,8,2] [] [] t134595 = true := by
  dsimp only [t134595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169788_ok]
  decide +kernel
def t134594 : CertTree := (.advance 6 8 t169787)
theorem t134594_ok : checkTreeNode 12 85 12 [1,3,0,9,6,11,5,7,0,8,2] [] [] t134594 = true := by
  dsimp only [t134594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169787_ok]
  decide +kernel
def t134593 : CertTree := (.conflictDup 0 3 3 5)
theorem t134593_ok : checkTreeNode 12 85 12 [1,3,11,9,6,0,5,7,0,8,2] [] [] t134593 = true := by
  decide +kernel
def t134592 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134592_ok : checkTreeNode 12 85 12 [1,3,0,9,6,0,5,7,0,8,2] [11] [] t134592 = true := by
  decide +kernel
def t134591 : CertTree := (.advance 6 8 t169786)
theorem t134591_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,5,7,8,9,2] [] [] t134591 = true := by
  dsimp only [t134591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169786_ok]
  decide +kernel
def t134590 : CertTree := (.advance 6 8 t169785)
theorem t134590_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,5,7,0,9,2] [] [] t134590 = true := by
  dsimp only [t134590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169785_ok]
  decide +kernel
def t134589 : CertTree := (.advance 6 8 t169784)
theorem t134589_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,7,10,9,2] [] [] t134589 = true := by
  dsimp only [t134589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169784_ok]
  decide +kernel
def t134588 : CertTree := (.advance 6 8 t169783)
theorem t134588_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,5,7,0,9,2] [] [] t134588 = true := by
  dsimp only [t134588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169783_ok]
  decide +kernel
def t134587 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t134587_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,5,11,9,8,2] [] [] t134587 = true := by
  decide +kernel
def t134586 : CertTree := (.conflictDup 3 5 8 10)
theorem t134586_ok : checkTreeNode 12 85 12 [1,3,0,11,6,7,5,0,9,8,2] [] [] t134586 = true := by
  decide +kernel
def t134585 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t134585_ok : checkTreeNode 12 85 12 [1,3,11,0,6,7,5,0,9,8,2] [] [] t134585 = true := by
  decide +kernel
def t134584 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t134584_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,5,0,9,8,2] [11] [] t134584 = true := by
  decide +kernel
def t134583 : CertTree := (.conflictDup 5 8 8 11)
theorem t134583_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,5,9,11,8,2] [] [] t134583 = true := by
  decide +kernel
def t134582 : CertTree := (.advance 5 7 t169782)
theorem t134582_ok : checkTreeNode 12 85 12 [1,3,0,11,6,7,5,9,0,8,2] [] [] t134582 = true := by
  dsimp only [t134582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169782_ok]
  decide +kernel
def t134581 : CertTree := (.conflictDup 1 3 6 8)
theorem t134581_ok : checkTreeNode 12 85 12 [1,3,11,0,6,7,5,9,0,8,2] [] [] t134581 = true := by
  decide +kernel
def t134580 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134580_ok : checkTreeNode 12 85 12 [1,3,0,0,6,7,5,9,0,8,2] [11] [] t134580 = true := by
  decide +kernel
def t134579 : CertTree := (.advance 5 7 t169781)
theorem t134579_ok : checkTreeNode 12 85 12 [1,3,0,9,6,7,5,0,11,8,2] [] [] t134579 = true := by
  dsimp only [t134579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169781_ok]
  decide +kernel
def t134578 : CertTree := (.advance 5 7 t169780)
theorem t134578_ok : checkTreeNode 12 85 12 [1,3,0,9,6,7,5,11,0,8,2] [] [] t134578 = true := by
  dsimp only [t134578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169780_ok]
  decide +kernel
def t134577 : CertTree := (.conflictDup 0 3 3 5)
theorem t134577_ok : checkTreeNode 12 85 12 [1,3,11,9,6,7,5,0,0,8,2] [] [] t134577 = true := by
  decide +kernel
def t134576 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134576_ok : checkTreeNode 12 85 12 [1,3,0,9,6,7,5,0,0,8,2] [11] [] t134576 = true := by
  decide +kernel
def t134575 : CertTree := (.advance 5 7 t169779)
theorem t134575_ok : checkTreeNode 12 85 12 [1,3,0,10,6,7,5,0,8,9,2] [] [] t134575 = true := by
  dsimp only [t134575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169779_ok]
  decide +kernel
def t134574 : CertTree := (.advance 5 7 t169778)
theorem t134574_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,5,10,0,9,2] [] [] t134574 = true := by
  dsimp only [t134574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169778_ok]
  decide +kernel
def t134573 : CertTree := (.branch false t169775 [(2,t169776),(5,t169777)])
theorem t134573_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,5,11,9,8,2] [] [] t134573 = true := by
  dsimp only [t134573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169775_ok,t169776_ok,t169777_ok]
  decide +kernel
def t134572 : CertTree := (.conflictDup 4 6 8 10)
theorem t134572_ok : checkTreeNode 12 85 12 [1,3,0,7,6,11,5,0,9,8,2] [] [] t134572 = true := by
  decide +kernel
def t134571 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t134571_ok : checkTreeNode 12 85 12 [1,3,11,7,6,0,5,0,9,8,2] [] [] t134571 = true := by
  decide +kernel
def t134570 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134570_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,5,0,9,8,2] [11] [] t134570 = true := by
  decide +kernel
def t134569 : CertTree := (.branch false t169772 [(2,t169773),(5,t169774)])
theorem t134569_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,5,9,11,8,2] [] [] t134569 = true := by
  dsimp only [t134569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169772_ok,t169773_ok,t169774_ok]
  decide +kernel
def t134568 : CertTree := (.branch false t169769 [(2,t169770),(8,t169771)])
theorem t134568_ok : checkTreeNode 12 85 12 [1,3,0,7,6,11,5,9,0,8,2] [] [] t134568 = true := by
  dsimp only [t134568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169769_ok,t169770_ok,t169771_ok]
  decide +kernel
def t134567 : CertTree := (.conflictDup 1 3 6 8)
theorem t134567_ok : checkTreeNode 12 85 12 [1,3,11,7,6,0,5,9,0,8,2] [] [] t134567 = true := by
  decide +kernel
def t134566 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134566_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,5,9,0,8,2] [11] [] t134566 = true := by
  decide +kernel
def t134565 : CertTree := (.branch false t169766 [(2,t169767),(7,t169768)])
theorem t134565_ok : checkTreeNode 12 85 12 [1,3,0,7,6,9,5,0,11,8,2] [] [] t134565 = true := by
  dsimp only [t134565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169766_ok,t169767_ok,t169768_ok]
  decide +kernel
def t134564 : CertTree := (.branch false t169763 [(2,t169764),(8,t169765)])
theorem t134564_ok : checkTreeNode 12 85 12 [1,3,0,7,6,9,5,11,0,8,2] [] [] t134564 = true := by
  dsimp only [t134564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169763_ok,t169764_ok,t169765_ok]
  decide +kernel
def t134563 : CertTree := (.conflictDup 1 3 5 7)
theorem t134563_ok : checkTreeNode 12 85 12 [1,3,11,7,6,9,5,0,0,8,2] [] [] t134563 = true := by
  decide +kernel
def t134562 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134562_ok : checkTreeNode 12 85 12 [1,3,0,7,6,9,5,0,0,8,2] [11] [] t134562 = true := by
  decide +kernel
def t134561 : CertTree := (.branch false t169760 [(2,t169761),(5,t169762)])
theorem t134561_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,5,10,8,9,2] [] [] t134561 = true := by
  dsimp only [t134561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169760_ok,t169761_ok,t169762_ok]
  decide +kernel
def t134560 : CertTree := (.branch false t169757 [(2,t169758),(7,t169759)])
theorem t134560_ok : checkTreeNode 12 85 12 [1,3,0,7,6,10,5,0,8,9,2] [] [] t134560 = true := by
  dsimp only [t134560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169757_ok,t169758_ok,t169759_ok]
  decide +kernel
def t134559 : CertTree := (.conflictDup 3 7 7 11)
theorem t134559_ok : checkTreeNode 12 85 12 [1,3,0,7,6,11,5,9,8,10,2] [] [] t134559 = true := by
  decide +kernel
def t134558 : CertTree := (.conflictDup 2 4 8 10)
theorem t134558_ok : checkTreeNode 12 85 12 [1,3,11,7,6,0,5,9,8,10,2] [] [] t134558 = true := by
  decide +kernel
def t134557 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134557_ok : checkTreeNode 12 85 12 [1,3,0,7,6,0,5,9,8,10,2] [11] [] t134557 = true := by
  decide +kernel
def t96360 : CertTree := (.branch false t134609 [(2,t134610),(3,t134611),(5,t134612)])
theorem t96360_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,9,7,8,2] [] [] t96360 = true := by
  dsimp only [t96360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134609_ok,t134610_ok,t134611_ok,t134612_ok]
  decide +kernel
def t96359 : CertTree := (.branch false t134605 [(3,t134606),(5,t134607),(7,t134608)])
theorem t96359_ok : checkTreeNode 12 85 11 [1,3,9,0,6,0,5,0,7,8,2] [] [] t96359 = true := by
  dsimp only [t96359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134605_ok,t134606_ok,t134607_ok,t134608_ok]
  decide +kernel
def t96358 : CertTree := (.conflictDup 4 6 8 10)
theorem t96358_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,5,8,7,9,2] [] [] t96358 = true := by
  decide +kernel
def t96357 : CertTree := (.conflictDup 3 5 8 10)
theorem t96357_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,5,8,7,9,2] [] [] t96357 = true := by
  decide +kernel
def t96356 : CertTree := (.conflictDup 1 3 6 8)
theorem t96356_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,5,8,7,9,2] [] [] t96356 = true := by
  decide +kernel
def t96355 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96355_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,8,7,9,2] [10] [] t96355 = true := by
  decide +kernel
def t96354 : CertTree := (.dual 16 [(1,p 0xf2c518828c2),(2,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t96354_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,10,7,9,2] [] [] t96354 = true := by
  decide +kernel
def t96353 : CertTree := (.conflictDup 3 5 8 10)
theorem t96353_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,5,0,7,9,2] [] [] t96353 = true := by
  decide +kernel
def t96352 : CertTree := (.conflictDup 1 3 5 7)
theorem t96352_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,5,0,7,9,2] [] [] t96352 = true := by
  decide +kernel
def t96351 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96351_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,0,7,9,2] [10] [] t96351 = true := by
  decide +kernel
def t96350 : CertTree := (.conflictDup 4 7 8 11)
theorem t96350_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,5,0,7,10,2] [] [] t96350 = true := by
  decide +kernel
def t96349 : CertTree := (.conflictDup 3 5 6 8)
theorem t96349_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,5,10,7,0,2] [] [] t96349 = true := by
  decide +kernel
def t96348 : CertTree := (.conflictDup 1 3 5 7)
theorem t96348_ok : checkTreeNode 12 85 11 [1,3,10,9,6,8,5,0,7,0,2] [] [] t96348 = true := by
  decide +kernel
def t96347 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96347_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,5,0,7,0,2] [10] [] t96347 = true := by
  decide +kernel
def t96346 : CertTree := (.advance 9 11 t134604)
theorem t96346_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,10,7,9,2] [] [] t96346 = true := by
  dsimp only [t96346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134604_ok]
  decide +kernel
def t96345 : CertTree := (.conflictDup 4 6 8 10)
theorem t96345_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,5,0,7,9,2] [] [] t96345 = true := by
  decide +kernel
def t96344 : CertTree := (.conflictDup 2 4 8 11)
theorem t96344_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,5,0,7,9,2] [] [] t96344 = true := by
  decide +kernel
def t96343 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96343_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,0,7,9,2] [10] [] t96343 = true := by
  decide +kernel
def t96342 : CertTree := (.conflictDup 0 3 9 11)
theorem t96342_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,5,9,7,10,2] [] [] t96342 = true := by
  decide +kernel
def t96341 : CertTree := (.conflictDup 4 6 7 9)
theorem t96341_ok : checkTreeNode 12 85 11 [1,3,8,0,6,10,5,9,7,0,2] [] [] t96341 = true := by
  decide +kernel
def t96340 : CertTree := (.conflictDup 3 5 7 9)
theorem t96340_ok : checkTreeNode 12 85 11 [1,3,8,10,6,0,5,9,7,0,2] [] [] t96340 = true := by
  decide +kernel
def t96339 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t96339_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,5,9,7,0,2] [10] [] t96339 = true := by
  decide +kernel
def t96338 : CertTree := (.conflictDup 0 3 9 11)
theorem t96338_ok : checkTreeNode 12 85 11 [1,3,8,0,6,9,5,0,7,10,2] [] [] t96338 = true := by
  decide +kernel
def t96337 : CertTree := (.conflictDup 4 6 6 8)
theorem t96337_ok : checkTreeNode 12 85 11 [1,3,8,0,6,9,5,10,7,0,2] [] [] t96337 = true := by
  decide +kernel
def t96336 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t96336_ok : checkTreeNode 12 85 11 [1,3,8,10,6,9,5,0,7,0,2] [] [] t96336 = true := by
  decide +kernel
def t96335 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t96335_ok : checkTreeNode 12 85 11 [1,3,8,0,6,9,5,0,7,0,2] [10] [] t96335 = true := by
  decide +kernel
def t96334 : CertTree := (.branch false t134600 [(2,t134601),(3,t134602),(5,t134603)])
theorem t96334_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,7,9,8,2] [] [] t96334 = true := by
  dsimp only [t96334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134600_ok,t134601_ok,t134602_ok,t134603_ok]
  decide +kernel
def t96333 : CertTree := (.branch false t134596 [(2,t134597),(3,t134598),(8,t134599)])
theorem t96333_ok : checkTreeNode 12 85 11 [1,3,0,0,6,9,5,7,0,8,2] [] [] t96333 = true := by
  dsimp only [t96333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134596_ok,t134597_ok,t134598_ok,t134599_ok]
  decide +kernel
def t96332 : CertTree := (.branch false t134592 [(2,t134593),(5,t134594),(8,t134595)])
theorem t96332_ok : checkTreeNode 12 85 11 [1,3,0,9,6,0,5,7,0,8,2] [] [] t96332 = true := by
  dsimp only [t96332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134592_ok,t134593_ok,t134594_ok,t134595_ok]
  decide +kernel
def t96331 : CertTree := (.conflictDup 5 7 7 9)
theorem t96331_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,5,7,8,9,2] [] [] t96331 = true := by
  decide +kernel
def t96330 : CertTree := (.advance 9 11 t134591)
theorem t96330_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,5,7,8,9,2] [] [] t96330 = true := by
  dsimp only [t96330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134591_ok]
  decide +kernel
def t96329 : CertTree := (.dual 2 [(2,p 0x63182108)] [])
theorem t96329_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,5,7,8,9,2] [] [] t96329 = true := by
  decide +kernel
def t96328 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96328_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,7,8,9,2] [10] [] t96328 = true := by
  decide +kernel
def t96327 : CertTree := (.conflictDup 4 7 8 10)
theorem t96327_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,7,10,9,2] [] [] t96327 = true := by
  decide +kernel
def t96326 : CertTree := (.advance 9 11 t134590)
theorem t96326_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,5,7,0,9,2] [] [] t96326 = true := by
  dsimp only [t96326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134590_ok]
  decide +kernel
def t96325 : CertTree := (.conflictDup 1 3 5 7)
theorem t96325_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,5,7,0,9,2] [] [] t96325 = true := by
  decide +kernel
def t96324 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t96324_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,7,0,9,2] [10] [] t96324 = true := by
  decide +kernel
def t96323 : CertTree := (.conflictDup 6 8 9 11)
theorem t96323_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,5,7,0,10,2] [] [] t96323 = true := by
  decide +kernel
def t96322 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t96322_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,5,7,10,0,2] [] [] t96322 = true := by
  decide +kernel
def t96321 : CertTree := (.conflictDup 1 3 5 7)
theorem t96321_ok : checkTreeNode 12 85 11 [1,3,10,9,6,8,5,7,0,0,2] [] [] t96321 = true := by
  decide +kernel
def t96320 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96320_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,5,7,0,0,2] [10] [] t96320 = true := by
  decide +kernel
def t96319 : CertTree := (.advance 9 11 t134589)
theorem t96319_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,7,10,9,2] [] [] t96319 = true := by
  dsimp only [t96319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134589_ok]
  decide +kernel
def t96318 : CertTree := (.advance 9 11 t134588)
theorem t96318_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,5,7,0,9,2] [] [] t96318 = true := by
  dsimp only [t96318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134588_ok]
  decide +kernel
def t96317 : CertTree := (.conflictDup 0 3 3 5)
theorem t96317_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,5,7,0,9,2] [] [] t96317 = true := by
  decide +kernel
def t96316 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t96316_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,7,0,9,2] [10] [] t96316 = true := by
  decide +kernel
def t96315 : CertTree := (.branch false t134584 [(2,t134585),(3,t134586),(7,t134587)])
theorem t96315_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,5,0,9,8,2] [] [] t96315 = true := by
  dsimp only [t96315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134584_ok,t134585_ok,t134586_ok,t134587_ok]
  decide +kernel
def t96314 : CertTree := (.branch false t134580 [(2,t134581),(3,t134582),(8,t134583)])
theorem t96314_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,5,9,0,8,2] [] [] t96314 = true := by
  dsimp only [t96314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134580_ok,t134581_ok,t134582_ok,t134583_ok]
  decide +kernel
def t96313 : CertTree := (.branch false t134576 [(2,t134577),(7,t134578),(8,t134579)])
theorem t96313_ok : checkTreeNode 12 85 11 [1,3,0,9,6,7,5,0,0,8,2] [] [] t96313 = true := by
  dsimp only [t96313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134576_ok,t134577_ok,t134578_ok,t134579_ok]
  decide +kernel
def t96312 : CertTree := (.conflictDup 4 7 7 9)
theorem t96312_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,5,10,8,9,2] [] [] t96312 = true := by
  decide +kernel
def t96311 : CertTree := (.advance 9 11 t134575)
theorem t96311_ok : checkTreeNode 12 85 11 [1,3,0,10,6,7,5,0,8,9,2] [] [] t96311 = true := by
  dsimp only [t96311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134575_ok]
  decide +kernel
def t96310 : CertTree := (.conflictDup 1 3 4 6)
theorem t96310_ok : checkTreeNode 12 85 11 [1,3,10,0,6,7,5,0,8,9,2] [] [] t96310 = true := by
  decide +kernel
def t96309 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96309_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,5,0,8,9,2] [10] [] t96309 = true := by
  decide +kernel
def t96308 : CertTree := (.conflictDup 5 7 9 11)
theorem t96308_ok : checkTreeNode 12 85 11 [1,3,0,9,6,7,5,0,8,10,2] [] [] t96308 = true := by
  decide +kernel
def t96307 : CertTree := (.conflictDup 4 7 7 9)
theorem t96307_ok : checkTreeNode 12 85 11 [1,3,0,9,6,7,5,10,8,0,2] [] [] t96307 = true := by
  decide +kernel
def t96306 : CertTree := (.conflictDup 1 3 4 6)
theorem t96306_ok : checkTreeNode 12 85 11 [1,3,10,9,6,7,5,0,8,0,2] [] [] t96306 = true := by
  decide +kernel
def t96305 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96305_ok : checkTreeNode 12 85 11 [1,3,0,9,6,7,5,0,8,0,2] [10] [] t96305 = true := by
  decide +kernel
def t96304 : CertTree := (.conflictDup 3 6 8 11)
theorem t96304_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,5,0,10,9,2] [] [] t96304 = true := by
  decide +kernel
def t96303 : CertTree := (.advance 9 11 t134574)
theorem t96303_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,5,10,0,9,2] [] [] t96303 = true := by
  dsimp only [t96303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134574_ok]
  decide +kernel
def t96302 : CertTree := (.conflictDup 2 4 4 7)
theorem t96302_ok : checkTreeNode 12 85 11 [1,3,10,8,6,7,5,0,0,9,2] [] [] t96302 = true := by
  decide +kernel
def t96301 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t96301_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,5,0,0,9,2] [10] [] t96301 = true := by
  decide +kernel
def t96300 : CertTree := (.conflictDup 5 7 9 11)
theorem t96300_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,5,0,9,10,2] [] [] t96300 = true := by
  decide +kernel
def t96299 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t96299_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,5,10,9,0,2] [] [] t96299 = true := by
  decide +kernel
def t96298 : CertTree := (.conflictDup 2 4 4 7)
theorem t96298_ok : checkTreeNode 12 85 11 [1,3,10,8,6,7,5,0,9,0,2] [] [] t96298 = true := by
  decide +kernel
def t96297 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96297_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,5,0,9,0,2] [10] [] t96297 = true := by
  decide +kernel
def t96296 : CertTree := (.branch false t134570 [(2,t134571),(5,t134572),(7,t134573)])
theorem t96296_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,5,0,9,8,2] [] [] t96296 = true := by
  dsimp only [t96296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134570_ok,t134571_ok,t134572_ok,t134573_ok]
  decide +kernel
def t96295 : CertTree := (.branch false t134566 [(2,t134567),(5,t134568),(8,t134569)])
theorem t96295_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,5,9,0,8,2] [] [] t96295 = true := by
  dsimp only [t96295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134566_ok,t134567_ok,t134568_ok,t134569_ok]
  decide +kernel
def t96294 : CertTree := (.branch false t134562 [(2,t134563),(7,t134564),(8,t134565)])
theorem t96294_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,5,0,0,8,2] [] [] t96294 = true := by
  dsimp only [t96294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134562_ok,t134563_ok,t134564_ok,t134565_ok]
  decide +kernel
def t96293 : CertTree := (.advance 9 11 t134561)
theorem t96293_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,5,10,8,9,2] [] [] t96293 = true := by
  dsimp only [t96293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134561_ok]
  decide +kernel
def t96292 : CertTree := (.advance 9 11 t134560)
theorem t96292_ok : checkTreeNode 12 85 11 [1,3,0,7,6,10,5,0,8,9,2] [] [] t96292 = true := by
  dsimp only [t96292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134560_ok]
  decide +kernel
def t96291 : CertTree := (.conflictDup 2 4 8 10)
theorem t96291_ok : checkTreeNode 12 85 11 [1,3,10,7,6,0,5,0,8,9,2] [] [] t96291 = true := by
  decide +kernel
def t96290 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96290_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,5,0,8,9,2] [10] [] t96290 = true := by
  decide +kernel
def t96289 : CertTree := (.branch false t134557 [(2,t134558),(5,t134559)])
theorem t96289_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,5,9,8,10,2] [] [] t96289 = true := by
  dsimp only [t96289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134557_ok,t134558_ok,t134559_ok]
  decide +kernel
def t96288 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96288_ok : checkTreeNode 12 85 11 [1,3,0,7,6,10,5,9,8,0,2] [] [] t96288 = true := by
  decide +kernel
def t96287 : CertTree := (.conflictDup 2 4 7 9)
theorem t96287_ok : checkTreeNode 12 85 11 [1,3,10,7,6,0,5,9,8,0,2] [] [] t96287 = true := by
  decide +kernel
def t96286 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t96286_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,5,9,8,0,2] [10] [] t96286 = true := by
  decide +kernel
def t96285 : CertTree := (.conflictDup 4 7 8 11)
theorem t96285_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,5,0,8,10,2] [] [] t96285 = true := by
  decide +kernel
def t96284 : CertTree := (.conflictDup 4 6 6 8)
theorem t96284_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,5,10,8,0,2] [] [] t96284 = true := by
  decide +kernel
def t96283 : CertTree := (.conflictDup 0 3 5 7)
theorem t96283_ok : checkTreeNode 12 85 11 [1,3,10,7,6,9,5,0,8,0,2] [] [] t96283 = true := by
  decide +kernel
def t96282 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96282_ok : checkTreeNode 12 85 11 [1,3,0,7,6,9,5,0,8,0,2] [10] [] t96282 = true := by
  decide +kernel
def t58924 : CertTree := (.advance 9 11 t96360)
theorem t58924_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,9,7,8,2] [] [] t58924 = true := by
  dsimp only [t58924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96360_ok]
  decide +kernel
def t58923 : CertTree := (.conflictDup 4 6 8 10)
theorem t58923_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,5,0,7,8,2] [] [] t58923 = true := by
  decide +kernel
def t58922 : CertTree := (.conflictDup 3 5 8 10)
theorem t58922_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,5,0,7,8,2] [] [] t58922 = true := by
  decide +kernel
def t58921 : CertTree := (.advance 9 11 t96359)
theorem t58921_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,5,0,7,8,2] [] [] t58921 = true := by
  dsimp only [t58921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96359_ok]
  decide +kernel
def t58920 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t58920_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,0,7,8,2] [9] [] t58920 = true := by
  decide +kernel
def t58919 : CertTree := (.branch false t96355 [(2,t96356),(3,t96357),(5,t96358)])
theorem t58919_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,8,7,9,2] [] [] t58919 = true := by
  dsimp only [t58919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96355_ok,t96356_ok,t96357_ok,t96358_ok]
  decide +kernel
def t58918 : CertTree := (.conflictDup 4 6 7 9)
theorem t58918_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,5,8,7,0,2] [] [] t58918 = true := by
  decide +kernel
def t58917 : CertTree := (.conflictDup 3 5 7 9)
theorem t58917_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,5,8,7,0,2] [] [] t58917 = true := by
  decide +kernel
def t58916 : CertTree := (.conflictDup 0 3 6 8)
theorem t58916_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,5,8,7,0,2] [] [] t58916 = true := by
  decide +kernel
def t58915 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58915_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,8,7,0,2] [9] [] t58915 = true := by
  decide +kernel
def t58914 : CertTree := (.branch false t96351 [(2,t96352),(3,t96353),(7,t96354)])
theorem t58914_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,0,7,9,2] [] [] t58914 = true := by
  dsimp only [t58914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96351_ok,t96352_ok,t96353_ok,t96354_ok]
  decide +kernel
def t58913 : CertTree := (.conflictDup 4 6 6 8)
theorem t58913_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,9,7,0,2] [] [] t58913 = true := by
  decide +kernel
def t58912 : CertTree := (.branch false t96347 [(2,t96348),(7,t96349),(9,t96350)])
theorem t58912_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,5,0,7,0,2] [] [] t58912 = true := by
  dsimp only [t58912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96347_ok,t96348_ok,t96349_ok,t96350_ok]
  decide +kernel
def t58911 : CertTree := (.conflictDup 0 3 5 7)
theorem t58911_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,5,0,7,0,2] [] [] t58911 = true := by
  decide +kernel
def t58910 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58910_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,0,7,0,2] [9] [] t58910 = true := by
  decide +kernel
def t58909 : CertTree := (.branch false t96343 [(2,t96344),(5,t96345),(7,t96346)])
theorem t58909_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,0,7,9,2] [] [] t58909 = true := by
  dsimp only [t58909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96343_ok,t96344_ok,t96345_ok,t96346_ok]
  decide +kernel
def t58908 : CertTree := (.conflictDup 3 5 6 8)
theorem t58908_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,9,7,0,2] [] [] t58908 = true := by
  decide +kernel
def t58907 : CertTree := (.conflictDup 3 5 5 7)
theorem t58907_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,5,0,7,0,2] [] [] t58907 = true := by
  decide +kernel
def t58906 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t58906_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,5,0,7,0,2] [] [] t58906 = true := by
  decide +kernel
def t58905 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58905_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,0,7,0,2] [9] [] t58905 = true := by
  decide +kernel
def t58904 : CertTree := (.conflictDup 1 3 9 11)
theorem t58904_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,5,0,7,9,2] [] [] t58904 = true := by
  decide +kernel
def t58903 : CertTree := (.branch false t96339 [(3,t96340),(5,t96341),(9,t96342)])
theorem t58903_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,5,9,7,0,2] [] [] t58903 = true := by
  dsimp only [t58903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96339_ok,t96340_ok,t96341_ok,t96342_ok]
  decide +kernel
def t58902 : CertTree := (.branch false t96335 [(3,t96336),(7,t96337),(9,t96338)])
theorem t58902_ok : checkTreeNode 12 85 10 [1,3,8,0,6,9,5,0,7,0,2] [] [] t58902 = true := by
  dsimp only [t58902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96335_ok,t96336_ok,t96337_ok,t96338_ok]
  decide +kernel
def t58901 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t58901_ok : checkTreeNode 12 85 10 [1,3,8,9,6,0,5,0,7,0,2] [] [] t58901 = true := by
  decide +kernel
def t58900 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t58900_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,5,0,7,0,2] [9] [] t58900 = true := by
  decide +kernel
def t58899 : CertTree := (.advance 9 11 t96334)
theorem t58899_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,7,9,8,2] [] [] t58899 = true := by
  dsimp only [t58899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96334_ok]
  decide +kernel
def t58898 : CertTree := (.advance 9 11 t96333)
theorem t58898_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,5,7,0,8,2] [] [] t58898 = true := by
  dsimp only [t58898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96333_ok]
  decide +kernel
def t58897 : CertTree := (.advance 9 11 t96332)
theorem t58897_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,5,7,0,8,2] [] [] t58897 = true := by
  dsimp only [t58897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96332_ok]
  decide +kernel
def t58896 : CertTree := (.conflictDup 1 3 6 8)
theorem t58896_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,5,7,0,8,2] [] [] t58896 = true := by
  decide +kernel
def t58895 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58895_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,7,0,8,2] [9] [] t58895 = true := by
  decide +kernel
def t58894 : CertTree := (.branch false t96328 [(2,t96329),(3,t96330),(5,t96331)])
theorem t58894_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,7,8,9,2] [] [] t58894 = true := by
  dsimp only [t58894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96328_ok,t96329_ok,t96330_ok,t96331_ok]
  decide +kernel
def t58893 : CertTree := (.conflictDup 4 6 7 9)
theorem t58893_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,5,7,8,0,2] [] [] t58893 = true := by
  decide +kernel
def t58892 : CertTree := (.conflictDup 3 5 7 9)
theorem t58892_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,5,7,8,0,2] [] [] t58892 = true := by
  decide +kernel
def t58891 : CertTree := (.conflictDup 1 3 6 8)
theorem t58891_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,5,7,8,0,2] [] [] t58891 = true := by
  decide +kernel
def t58890 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58890_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,7,8,0,2] [9] [] t58890 = true := by
  decide +kernel
def t58889 : CertTree := (.branch false t96324 [(2,t96325),(3,t96326),(8,t96327)])
theorem t58889_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,7,0,9,2] [] [] t58889 = true := by
  dsimp only [t58889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96324_ok,t96325_ok,t96326_ok,t96327_ok]
  decide +kernel
def t58888 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58888_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,7,9,0,2] [] [] t58888 = true := by
  decide +kernel
def t58887 : CertTree := (.branch false t96320 [(2,t96321),(8,t96322),(9,t96323)])
theorem t58887_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,5,7,0,0,2] [] [] t58887 = true := by
  dsimp only [t58887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96320_ok,t96321_ok,t96322_ok,t96323_ok]
  decide +kernel
def t58886 : CertTree := (.conflictDup 1 3 6 8)
theorem t58886_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,5,7,0,0,2] [] [] t58886 = true := by
  decide +kernel
def t58885 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58885_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,7,0,0,2] [9] [] t58885 = true := by
  decide +kernel
def t58884 : CertTree := (.branch false t96316 [(2,t96317),(5,t96318),(8,t96319)])
theorem t58884_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,7,0,9,2] [] [] t58884 = true := by
  dsimp only [t58884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96316_ok,t96317_ok,t96318_ok,t96319_ok]
  decide +kernel
def t58883 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t58883_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,7,9,0,2] [] [] t58883 = true := by
  decide +kernel
def t58882 : CertTree := (.conflictDup 3 5 5 7)
theorem t58882_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,5,7,0,0,2] [] [] t58882 = true := by
  decide +kernel
def t58881 : CertTree := (.conflictDup 1 3 6 8)
theorem t58881_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,5,7,0,0,2] [] [] t58881 = true := by
  decide +kernel
def t58880 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t58880_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,7,0,0,2] [9] [] t58880 = true := by
  decide +kernel
def t58879 : CertTree := (.advance 9 11 t96315)
theorem t58879_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,5,0,9,8,2] [] [] t58879 = true := by
  dsimp only [t58879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96315_ok]
  decide +kernel
def t58878 : CertTree := (.advance 9 11 t96314)
theorem t58878_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,5,9,0,8,2] [] [] t58878 = true := by
  dsimp only [t58878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96314_ok]
  decide +kernel
def t58877 : CertTree := (.advance 9 11 t96313)
theorem t58877_ok : checkTreeNode 12 85 10 [1,3,0,9,6,7,5,0,0,8,2] [] [] t58877 = true := by
  dsimp only [t58877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96313_ok]
  decide +kernel
def t58876 : CertTree := (.conflictDup 1 3 5 7)
theorem t58876_ok : checkTreeNode 12 85 10 [1,3,9,0,6,7,5,0,0,8,2] [] [] t58876 = true := by
  decide +kernel
def t58875 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t58875_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,5,0,0,8,2] [9] [] t58875 = true := by
  decide +kernel
def t58874 : CertTree := (.branch false t96309 [(2,t96310),(3,t96311),(7,t96312)])
theorem t58874_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,5,0,8,9,2] [] [] t58874 = true := by
  dsimp only [t58874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96309_ok,t96310_ok,t96311_ok,t96312_ok]
  decide +kernel
def t58873 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58873_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,5,9,8,0,2] [] [] t58873 = true := by
  decide +kernel
def t58872 : CertTree := (.branch false t96305 [(2,t96306),(7,t96307),(9,t96308)])
theorem t58872_ok : checkTreeNode 12 85 10 [1,3,0,9,6,7,5,0,8,0,2] [] [] t58872 = true := by
  dsimp only [t58872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96305_ok,t96306_ok,t96307_ok,t96308_ok]
  decide +kernel
def t58871 : CertTree := (.conflictDup 1 3 5 7)
theorem t58871_ok : checkTreeNode 12 85 10 [1,3,9,0,6,7,5,0,8,0,2] [] [] t58871 = true := by
  decide +kernel
def t58870 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58870_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,5,0,8,0,2] [9] [] t58870 = true := by
  decide +kernel
def t58869 : CertTree := (.branch false t96301 [(2,t96302),(7,t96303),(8,t96304)])
theorem t58869_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,5,0,0,9,2] [] [] t58869 = true := by
  dsimp only [t58869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96301_ok,t96302_ok,t96303_ok,t96304_ok]
  decide +kernel
def t58868 : CertTree := (.branch false t96297 [(2,t96298),(7,t96299),(9,t96300)])
theorem t58868_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,5,0,9,0,2] [] [] t58868 = true := by
  dsimp only [t58868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96297_ok,t96298_ok,t96299_ok,t96300_ok]
  decide +kernel
def t58867 : CertTree := (.conflictDup 3 5 6 8)
theorem t58867_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,5,9,0,0,2] [] [] t58867 = true := by
  decide +kernel
def t58866 : CertTree := (.conflictDup 1 3 5 7)
theorem t58866_ok : checkTreeNode 12 85 10 [1,3,9,8,6,7,5,0,0,0,2] [] [] t58866 = true := by
  decide +kernel
def t58865 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58865_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,5,0,0,0,2] [9] [] t58865 = true := by
  decide +kernel
def t58864 : CertTree := (.advance 9 11 t96296)
theorem t58864_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,5,0,9,8,2] [] [] t58864 = true := by
  dsimp only [t58864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96296_ok]
  decide +kernel
def t58863 : CertTree := (.advance 9 11 t96295)
theorem t58863_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,5,9,0,8,2] [] [] t58863 = true := by
  dsimp only [t58863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96295_ok]
  decide +kernel
def t58862 : CertTree := (.advance 9 11 t96294)
theorem t58862_ok : checkTreeNode 12 85 10 [1,3,0,7,6,9,5,0,0,8,2] [] [] t58862 = true := by
  dsimp only [t58862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96294_ok]
  decide +kernel
def t58861 : CertTree := (.conflictDup 0 3 3 5)
theorem t58861_ok : checkTreeNode 12 85 10 [1,3,9,7,6,0,5,0,0,8,2] [] [] t58861 = true := by
  decide +kernel
def t58860 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t58860_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,5,0,0,8,2] [9] [] t58860 = true := by
  decide +kernel
def t58859 : CertTree := (.branch false t96290 [(2,t96291),(5,t96292),(7,t96293)])
theorem t58859_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,5,0,8,9,2] [] [] t58859 = true := by
  dsimp only [t58859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96290_ok,t96291_ok,t96292_ok,t96293_ok]
  decide +kernel
def t58858 : CertTree := (.branch false t96286 [(2,t96287),(5,t96288),(9,t96289)])
theorem t58858_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,5,9,8,0,2] [] [] t58858 = true := by
  dsimp only [t58858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96286_ok,t96287_ok,t96288_ok,t96289_ok]
  decide +kernel
def t58857 : CertTree := (.branch false t96282 [(2,t96283),(7,t96284),(9,t96285)])
theorem t58857_ok : checkTreeNode 12 85 10 [1,3,0,7,6,9,5,0,8,0,2] [] [] t58857 = true := by
  dsimp only [t58857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96282_ok,t96283_ok,t96284_ok,t96285_ok]
  decide +kernel
def t58856 : CertTree := (.conflictDup 0 3 3 5)
theorem t58856_ok : checkTreeNode 12 85 10 [1,3,9,7,6,0,5,0,8,0,2] [] [] t58856 = true := by
  decide +kernel
def t58855 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58855_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,5,0,8,0,2] [9] [] t58855 = true := by
  decide +kernel
def t31243 : CertTree := (.branch false t58920 [(2,t58921),(3,t58922),(5,t58923),(7,t58924)])
theorem t31243_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,0,7,8,2] [] [] t31243 = true := by
  dsimp only [t31243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58920_ok,t58921_ok,t58922_ok,t58923_ok,t58924_ok]
  decide +kernel
def t31242 : CertTree := (.branch false t58915 [(2,t58916),(3,t58917),(5,t58918),(9,t58919)])
theorem t31242_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,8,7,0,2] [] [] t31242 = true := by
  dsimp only [t31242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58915_ok,t58916_ok,t58917_ok,t58918_ok,t58919_ok]
  decide +kernel
def t31241 : CertTree := (.branch false t58910 [(2,t58911),(3,t58912),(7,t58913),(9,t58914)])
theorem t31241_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,5,0,7,0,2] [] [] t31241 = true := by
  dsimp only [t31241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58910_ok,t58911_ok,t58912_ok,t58913_ok,t58914_ok]
  decide +kernel
def t31240 : CertTree := (.branch false t58905 [(2,t58906),(5,t58907),(7,t58908),(9,t58909)])
theorem t31240_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,5,0,7,0,2] [] [] t31240 = true := by
  dsimp only [t31240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58905_ok,t58906_ok,t58907_ok,t58908_ok,t58909_ok]
  decide +kernel
def t31239 : CertTree := (.branch false t58900 [(3,t58901),(5,t58902),(7,t58903),(9,t58904)])
theorem t31239_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,5,0,7,0,2] [] [] t31239 = true := by
  dsimp only [t31239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58900_ok,t58901_ok,t58902_ok,t58903_ok,t58904_ok]
  decide +kernel
def t31238 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t31238_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,0,7,0,2] [8] [] t31238 = true := by
  decide +kernel
def t31237 : CertTree := (.branch false t58895 [(2,t58896),(3,t58897),(5,t58898),(8,t58899)])
theorem t31237_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,7,0,8,2] [] [] t31237 = true := by
  dsimp only [t31237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58895_ok,t58896_ok,t58897_ok,t58898_ok,t58899_ok]
  decide +kernel
def t31236 : CertTree := (.branch false t58890 [(2,t58891),(3,t58892),(5,t58893),(9,t58894)])
theorem t31236_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,7,8,0,2] [] [] t31236 = true := by
  dsimp only [t31236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58890_ok,t58891_ok,t58892_ok,t58893_ok,t58894_ok]
  decide +kernel
def t31235 : CertTree := (.branch false t58885 [(2,t58886),(3,t58887),(8,t58888),(9,t58889)])
theorem t31235_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,5,7,0,0,2] [] [] t31235 = true := by
  dsimp only [t31235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58885_ok,t58886_ok,t58887_ok,t58888_ok,t58889_ok]
  decide +kernel
def t31234 : CertTree := (.branch false t58880 [(2,t58881),(5,t58882),(8,t58883),(9,t58884)])
theorem t31234_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,5,7,0,0,2] [] [] t31234 = true := by
  dsimp only [t31234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58880_ok,t58881_ok,t58882_ok,t58883_ok,t58884_ok]
  decide +kernel
def t31233 : CertTree := (.conflictDup 0 3 6 8)
theorem t31233_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,5,7,0,0,2] [] [] t31233 = true := by
  decide +kernel
def t31232 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t31232_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,7,0,0,2] [8] [] t31232 = true := by
  decide +kernel
def t31231 : CertTree := (.branch false t58875 [(2,t58876),(3,t58877),(7,t58878),(8,t58879)])
theorem t31231_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,5,0,0,8,2] [] [] t31231 = true := by
  dsimp only [t31231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58875_ok,t58876_ok,t58877_ok,t58878_ok,t58879_ok]
  decide +kernel
def t31230 : CertTree := (.branch false t58870 [(2,t58871),(3,t58872),(7,t58873),(9,t58874)])
theorem t31230_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,5,0,8,0,2] [] [] t31230 = true := by
  dsimp only [t31230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58870_ok,t58871_ok,t58872_ok,t58873_ok,t58874_ok]
  decide +kernel
def t31229 : CertTree := (.conflictDup 4 6 6 8)
theorem t31229_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,5,8,0,0,2] [] [] t31229 = true := by
  decide +kernel
def t31228 : CertTree := (.branch false t58865 [(2,t58866),(7,t58867),(8,t58868),(9,t58869)])
theorem t31228_ok : checkTreeNode 12 85 9 [1,3,0,8,6,7,5,0,0,0,2] [] [] t31228 = true := by
  dsimp only [t31228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58865_ok,t58866_ok,t58867_ok,t58868_ok,t58869_ok]
  decide +kernel
def t31227 : CertTree := (.conflictDup 0 3 5 7)
theorem t31227_ok : checkTreeNode 12 85 9 [1,3,8,0,6,7,5,0,0,0,2] [] [] t31227 = true := by
  decide +kernel
def t31226 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t31226_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,5,0,0,0,2] [8] [] t31226 = true := by
  decide +kernel
def t31225 : CertTree := (.branch false t58860 [(2,t58861),(5,t58862),(7,t58863),(8,t58864)])
theorem t31225_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,5,0,0,8,2] [] [] t31225 = true := by
  dsimp only [t31225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58860_ok,t58861_ok,t58862_ok,t58863_ok,t58864_ok]
  decide +kernel
def t31224 : CertTree := (.branch false t58855 [(2,t58856),(5,t58857),(7,t58858),(9,t58859)])
theorem t31224_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,5,0,8,0,2] [] [] t31224 = true := by
  dsimp only [t31224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58855_ok,t58856_ok,t58857_ok,t58858_ok,t58859_ok]
  decide +kernel
def t31223 : CertTree := (.conflictDup 3 5 6 8)
theorem t31223_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,5,8,0,0,2] [] [] t31223 = true := by
  decide +kernel
def t31222 : CertTree := (.conflictDup 3 5 5 7)
theorem t31222_ok : checkTreeNode 12 85 9 [1,3,0,7,6,8,5,0,0,0,2] [] [] t31222 = true := by
  decide +kernel
def t31221 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t31221_ok : checkTreeNode 12 85 9 [1,3,8,7,6,0,5,0,0,0,2] [] [] t31221 = true := by
  decide +kernel
def t31220 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t31220_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,5,0,0,0,2] [8] [] t31220 = true := by
  decide +kernel
def t15594 : CertTree := (.branch false t31238 [(2,t31239),(3,t31240),(5,t31241),(7,t31242),(9,t31243)])
theorem t15594_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,0,7,0,2] [] [] t15594 = true := by
  dsimp only [t15594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31238_ok,t31239_ok,t31240_ok,t31241_ok,t31242_ok,t31243_ok]
  decide +kernel
def t15593 : CertTree := (.branch false t31232 [(2,t31233),(3,t31234),(5,t31235),(8,t31236),(9,t31237)])
theorem t15593_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,7,0,0,2] [] [] t15593 = true := by
  dsimp only [t15593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31232_ok,t31233_ok,t31234_ok,t31235_ok,t31236_ok,t31237_ok]
  decide +kernel
def t15592 : CertTree := (.branch false t31226 [(2,t31227),(3,t31228),(7,t31229),(8,t31230),(9,t31231)])
theorem t15592_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,5,0,0,0,2] [] [] t15592 = true := by
  dsimp only [t15592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31226_ok,t31227_ok,t31228_ok,t31229_ok,t31230_ok,t31231_ok]
  decide +kernel
def t15591 : CertTree := (.branch false t31220 [(2,t31221),(5,t31222),(7,t31223),(8,t31224),(9,t31225)])
theorem t15591_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,5,0,0,0,2] [] [] t15591 = true := by
  dsimp only [t15591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31220_ok,t31221_ok,t31222_ok,t31223_ok,t31224_ok,t31225_ok]
  decide +kernel
end Pure12L85
