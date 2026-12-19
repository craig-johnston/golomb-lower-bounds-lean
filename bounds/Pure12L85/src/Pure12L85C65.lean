import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188788 : CertTree := (.conflictDup 6 8 8 11)
theorem t188788_ok : checkTreeNode 12 85 14 [1,10,12,7,0,2,4,13,9,5,3] [] [] t188788 = true := by
  decide +kernel
def t188787 : CertTree := (.conflictDup 2 4 4 7)
theorem t188787_ok : checkTreeNode 12 85 14 [1,10,12,7,13,2,4,0,9,5,3] [] [] t188787 = true := by
  decide +kernel
def t188786 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188786_ok : checkTreeNode 12 85 14 [1,10,12,7,0,2,4,0,9,5,3] [13] [] t188786 = true := by
  decide +kernel
def t188785 : CertTree := (.conflictDup 0 4 7 10)
theorem t188785_ok : checkTreeNode 12 85 14 [1,11,9,7,0,2,4,13,10,5,3] [] [] t188785 = true := by
  decide +kernel
def t188784 : CertTree := (.conflictDup 4 6 8 10)
theorem t188784_ok : checkTreeNode 12 85 14 [1,11,9,7,13,2,4,0,10,5,3] [] [] t188784 = true := by
  decide +kernel
def t188783 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188783_ok : checkTreeNode 12 85 14 [1,11,9,7,0,2,4,0,10,5,3] [13] [] t188783 = true := by
  decide +kernel
def t188782 : CertTree := (.conflictDup 6 8 8 11)
theorem t188782_ok : checkTreeNode 12 85 14 [1,7,11,10,0,2,4,13,5,9,3] [] [] t188782 = true := by
  decide +kernel
def t188781 : CertTree := (.conflictDup 0 3 4 7)
theorem t188781_ok : checkTreeNode 12 85 14 [1,7,11,10,13,2,4,0,5,9,3] [] [] t188781 = true := by
  decide +kernel
def t188780 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188780_ok : checkTreeNode 12 85 14 [1,7,11,10,0,2,4,0,5,9,3] [13] [] t188780 = true := by
  decide +kernel
def t188779 : CertTree := (.conflictDup 1 4 6 9)
theorem t188779_ok : checkTreeNode 12 85 14 [1,11,5,9,0,2,4,13,8,7,3] [] [] t188779 = true := by
  decide +kernel
def t188778 : CertTree := (.conflictDup 4 6 8 10)
theorem t188778_ok : checkTreeNode 12 85 14 [1,11,5,9,13,2,4,0,8,7,3] [] [] t188778 = true := by
  decide +kernel
def t188777 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188777_ok : checkTreeNode 12 85 14 [1,11,5,9,0,2,4,0,8,7,3] [13] [] t188777 = true := by
  decide +kernel
def t162028 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162028_ok : checkTreeNode 12 85 13 [1,10,0,7,0,2,4,12,9,5,3] [] [] t162028 = true := by
  decide +kernel
def t162027 : CertTree := (.conflictDup 4 6 8 10)
theorem t162027_ok : checkTreeNode 12 85 13 [1,10,0,7,12,2,4,0,9,5,3] [] [] t162027 = true := by
  decide +kernel
def t162026 : CertTree := (.branch false t188786 [(4,t188787),(7,t188788)])
theorem t162026_ok : checkTreeNode 12 85 13 [1,10,12,7,0,2,4,0,9,5,3] [] [] t162026 = true := by
  dsimp only [t162026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188786_ok,t188787_ok,t188788_ok]
  decide +kernel
def t162025 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162025_ok : checkTreeNode 12 85 13 [1,10,0,7,0,2,4,0,9,5,3] [12] [] t162025 = true := by
  decide +kernel
def t162024 : CertTree := (.branch false t188783 [(4,t188784),(7,t188785)])
theorem t162024_ok : checkTreeNode 12 85 13 [1,11,9,7,0,2,4,0,10,5,3] [] [] t162024 = true := by
  dsimp only [t162024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188783_ok,t188784_ok,t188785_ok]
  decide +kernel
def t162023 : CertTree := (.conflictDup 0 3 8 11)
theorem t162023_ok : checkTreeNode 12 85 13 [1,10,9,7,0,2,4,0,12,5,3] [] [] t162023 = true := by
  decide +kernel
def t162022 : CertTree := (.conflictDup 2 4 6 8)
theorem t162022_ok : checkTreeNode 12 85 13 [1,10,9,7,0,2,4,12,0,5,3] [] [] t162022 = true := by
  decide +kernel
def t162021 : CertTree := (.conflictDup 1 3 3 5)
theorem t162021_ok : checkTreeNode 12 85 13 [1,10,9,7,12,2,4,0,0,5,3] [] [] t162021 = true := by
  decide +kernel
def t162020 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162020_ok : checkTreeNode 12 85 13 [1,10,9,7,0,2,4,0,0,5,3] [12] [] t162020 = true := by
  decide +kernel
def t162019 : CertTree := (.conflictDup 6 8 8 10)
theorem t162019_ok : checkTreeNode 12 85 13 [1,9,0,7,0,2,4,12,11,5,3] [] [] t162019 = true := by
  decide +kernel
def t162018 : CertTree := (.conflictDup 3 5 8 11)
theorem t162018_ok : checkTreeNode 12 85 13 [1,9,0,7,12,2,4,0,11,5,3] [] [] t162018 = true := by
  decide +kernel
def t162017 : CertTree := (.conflictDup 2 4 8 11)
theorem t162017_ok : checkTreeNode 12 85 13 [1,9,12,7,0,2,4,0,11,5,3] [] [] t162017 = true := by
  decide +kernel
def t162016 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162016_ok : checkTreeNode 12 85 13 [1,9,0,7,0,2,4,0,11,5,3] [12] [] t162016 = true := by
  decide +kernel
def t162015 : CertTree := (.conflictDup 1 3 8 11)
theorem t162015_ok : checkTreeNode 12 85 13 [1,9,11,7,0,2,4,0,12,5,3] [] [] t162015 = true := by
  decide +kernel
def t162014 : CertTree := (.conflictDup 2 4 5 8)
theorem t162014_ok : checkTreeNode 12 85 13 [1,9,11,7,0,2,4,12,0,5,3] [] [] t162014 = true := by
  decide +kernel
def t162013 : CertTree := (.conflictDup 2 4 4 7)
theorem t162013_ok : checkTreeNode 12 85 13 [1,9,11,7,12,2,4,0,0,5,3] [] [] t162013 = true := by
  decide +kernel
def t162012 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162012_ok : checkTreeNode 12 85 13 [1,9,11,7,0,2,4,0,0,5,3] [12] [] t162012 = true := by
  decide +kernel
def t162011 : CertTree := (.conflictDup 1 3 8 10)
theorem t162011_ok : checkTreeNode 12 85 13 [1,10,7,9,0,2,4,0,12,5,3] [] [] t162011 = true := by
  decide +kernel
def t162010 : CertTree := (.conflictDup 2 4 6 8)
theorem t162010_ok : checkTreeNode 12 85 13 [1,10,7,9,0,2,4,12,0,5,3] [] [] t162010 = true := by
  decide +kernel
def t162009 : CertTree := (.conflictDup 0 3 4 7)
theorem t162009_ok : checkTreeNode 12 85 13 [1,10,7,9,12,2,4,0,0,5,3] [] [] t162009 = true := by
  decide +kernel
def t162008 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162008_ok : checkTreeNode 12 85 13 [1,10,7,9,0,2,4,0,0,5,3] [12] [] t162008 = true := by
  decide +kernel
def t162007 : CertTree := (.branch false t188780 [(4,t188781),(7,t188782)])
theorem t162007_ok : checkTreeNode 12 85 13 [1,7,11,10,0,2,4,0,5,9,3] [] [] t162007 = true := by
  dsimp only [t162007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188780_ok,t188781_ok,t188782_ok]
  decide +kernel
def t162006 : CertTree := (.conflictDup 5 8 8 11)
theorem t162006_ok : checkTreeNode 12 85 13 [1,7,9,11,0,2,4,12,5,10,3] [] [] t162006 = true := by
  decide +kernel
def t162005 : CertTree := (.conflictDup 4 7 8 11)
theorem t162005_ok : checkTreeNode 12 85 13 [1,7,9,11,12,2,4,0,5,10,3] [] [] t162005 = true := by
  decide +kernel
def t162004 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t162004_ok : checkTreeNode 12 85 13 [1,7,9,11,0,2,4,0,5,10,3] [12] [] t162004 = true := by
  decide +kernel
def t162003 : CertTree := (.branch false t188777 [(4,t188778),(7,t188779)])
theorem t162003_ok : checkTreeNode 12 85 13 [1,11,5,9,0,2,4,0,8,7,3] [] [] t162003 = true := by
  dsimp only [t162003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188777_ok,t188778_ok,t188779_ok]
  decide +kernel
def t123993 : CertTree := (.branch false t162025 [(2,t162026),(4,t162027),(7,t162028)])
theorem t123993_ok : checkTreeNode 12 85 12 [1,10,0,7,0,2,4,0,9,5,3] [] [] t123993 = true := by
  dsimp only [t123993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162025_ok,t162026_ok,t162027_ok,t162028_ok]
  decide +kernel
def t123992 : CertTree := (.conflictDup 6 8 8 10)
theorem t123992_ok : checkTreeNode 12 85 12 [1,0,9,7,0,2,4,11,10,5,3] [] [] t123992 = true := by
  decide +kernel
def t123991 : CertTree := (.conflictDup 3 5 8 11)
theorem t123991_ok : checkTreeNode 12 85 12 [1,0,9,7,11,2,4,0,10,5,3] [] [] t123991 = true := by
  decide +kernel
def t123990 : CertTree := (.advance 0 2 t162024)
theorem t123990_ok : checkTreeNode 12 85 12 [1,11,9,7,0,2,4,0,10,5,3] [] [] t123990 = true := by
  dsimp only [t123990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162024_ok]
  decide +kernel
def t123989 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123989_ok : checkTreeNode 12 85 12 [1,0,9,7,0,2,4,0,10,5,3] [11] [] t123989 = true := by
  decide +kernel
def t123988 : CertTree := (.branch false t162020 [(4,t162021),(7,t162022),(8,t162023)])
theorem t123988_ok : checkTreeNode 12 85 12 [1,10,9,7,0,2,4,0,0,5,3] [] [] t123988 = true := by
  dsimp only [t123988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162020_ok,t162021_ok,t162022_ok,t162023_ok]
  decide +kernel
def t123987 : CertTree := (.branch false t162016 [(2,t162017),(4,t162018),(7,t162019)])
theorem t123987_ok : checkTreeNode 12 85 12 [1,9,0,7,0,2,4,0,11,5,3] [] [] t123987 = true := by
  dsimp only [t123987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162016_ok,t162017_ok,t162018_ok,t162019_ok]
  decide +kernel
def t123986 : CertTree := (.dual 9996 [(333,p 0x5cb4a05a4e2d262241483c618830c2),(500,p 0x5cb4a05a4e2d2622414834418820c2),(1667,p 0x18c6)] [])
theorem t123986_ok : checkTreeNode 12 85 12 [1,9,0,7,0,2,4,11,0,5,3] [] [] t123986 = true := by
  decide +kernel
def t123985 : CertTree := (.dual 50 [(3,p 0x5d72d0716830841442083c618828c2),(2,p 0x174c841c420c2c418820c2),(6,p 0x4a52)] [])
theorem t123985_ok : checkTreeNode 12 85 12 [1,9,0,7,11,2,4,0,0,5,3] [] [] t123985 = true := by
  decide +kernel
def t123984 : CertTree := (.branch false t162012 [(4,t162013),(7,t162014),(8,t162015)])
theorem t123984_ok : checkTreeNode 12 85 12 [1,9,11,7,0,2,4,0,0,5,3] [] [] t123984 = true := by
  dsimp only [t123984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162012_ok,t162013_ok,t162014_ok,t162015_ok]
  decide +kernel
def t123983 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123983_ok : checkTreeNode 12 85 12 [1,9,0,7,0,2,4,0,0,5,3] [11] [] t123983 = true := by
  decide +kernel
def t123982 : CertTree := (.conflictDup 6 8 8 10)
theorem t123982_ok : checkTreeNode 12 85 12 [1,0,7,9,0,2,4,11,10,5,3] [] [] t123982 = true := by
  decide +kernel
def t123981 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t123981_ok : checkTreeNode 12 85 12 [1,0,7,9,11,2,4,0,10,5,3] [] [] t123981 = true := by
  decide +kernel
def t123980 : CertTree := (.conflictDup 1 3 8 11)
theorem t123980_ok : checkTreeNode 12 85 12 [1,11,7,9,0,2,4,0,10,5,3] [] [] t123980 = true := by
  decide +kernel
def t123979 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123979_ok : checkTreeNode 12 85 12 [1,0,7,9,0,2,4,0,10,5,3] [11] [] t123979 = true := by
  decide +kernel
def t123978 : CertTree := (.branch false t162008 [(4,t162009),(7,t162010),(8,t162011)])
theorem t123978_ok : checkTreeNode 12 85 12 [1,10,7,9,0,2,4,0,0,5,3] [] [] t123978 = true := by
  dsimp only [t123978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162008_ok,t162009_ok,t162010_ok,t162011_ok]
  decide +kernel
def t123977 : CertTree := (.conflictDup 5 8 8 11)
theorem t123977_ok : checkTreeNode 12 85 12 [1,7,0,10,0,2,4,11,5,9,3] [] [] t123977 = true := by
  decide +kernel
def t123976 : CertTree := (.conflictDup 4 7 8 11)
theorem t123976_ok : checkTreeNode 12 85 12 [1,7,0,10,11,2,4,0,5,9,3] [] [] t123976 = true := by
  decide +kernel
def t123975 : CertTree := (.advance 9 11 t162007)
theorem t123975_ok : checkTreeNode 12 85 12 [1,7,11,10,0,2,4,0,5,9,3] [] [] t123975 = true := by
  dsimp only [t123975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162007_ok]
  decide +kernel
def t123974 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123974_ok : checkTreeNode 12 85 12 [1,7,0,10,0,2,4,0,5,9,3] [11] [] t123974 = true := by
  decide +kernel
def t123973 : CertTree := (.conflictDup 6 8 8 10)
theorem t123973_ok : checkTreeNode 12 85 12 [1,7,9,0,0,2,4,11,5,10,3] [] [] t123973 = true := by
  decide +kernel
def t123972 : CertTree := (.conflictDup 4 6 9 11)
theorem t123972_ok : checkTreeNode 12 85 12 [1,7,9,0,11,2,4,0,5,10,3] [] [] t123972 = true := by
  decide +kernel
def t123971 : CertTree := (.branch false t162004 [(4,t162005),(7,t162006)])
theorem t123971_ok : checkTreeNode 12 85 12 [1,7,9,11,0,2,4,0,5,10,3] [] [] t123971 = true := by
  dsimp only [t123971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162004_ok,t162005_ok,t162006_ok]
  decide +kernel
def t123970 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t123970_ok : checkTreeNode 12 85 12 [1,7,9,0,0,2,4,0,5,10,3] [11] [] t123970 = true := by
  decide +kernel
def t123969 : CertTree := (.conflictDup 6 8 8 10)
theorem t123969_ok : checkTreeNode 12 85 12 [1,0,5,9,0,2,4,11,8,7,3] [] [] t123969 = true := by
  decide +kernel
def t123968 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t123968_ok : checkTreeNode 12 85 12 [1,0,5,9,11,2,4,0,8,7,3] [] [] t123968 = true := by
  decide +kernel
def t123967 : CertTree := (.advance 0 2 t162003)
theorem t123967_ok : checkTreeNode 12 85 12 [1,11,5,9,0,2,4,0,8,7,3] [] [] t123967 = true := by
  dsimp only [t123967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162003_ok]
  decide +kernel
def t123966 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123966_ok : checkTreeNode 12 85 12 [1,0,5,9,0,2,4,0,8,7,3] [11] [] t123966 = true := by
  decide +kernel
def t123965 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t123965_ok : checkTreeNode 12 85 12 [1,0,5,8,0,2,4,11,9,7,3] [] [] t123965 = true := by
  decide +kernel
def t123964 : CertTree := (.conflictDup 3 5 8 11)
theorem t123964_ok : checkTreeNode 12 85 12 [1,0,5,8,11,2,4,0,9,7,3] [] [] t123964 = true := by
  decide +kernel
def t123963 : CertTree := (.conflictDup 1 3 8 10)
theorem t123963_ok : checkTreeNode 12 85 12 [1,11,5,8,0,2,4,0,9,7,3] [] [] t123963 = true := by
  decide +kernel
def t123962 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123962_ok : checkTreeNode 12 85 12 [1,0,5,8,0,2,4,0,9,7,3] [11] [] t123962 = true := by
  decide +kernel
def t86963 : CertTree := (.conflictDup 6 8 8 10)
theorem t86963_ok : checkTreeNode 12 85 11 [1,0,0,7,0,2,4,10,9,5,3] [] [] t86963 = true := by
  decide +kernel
def t86962 : CertTree := (.conflictDup 3 5 8 11)
theorem t86962_ok : checkTreeNode 12 85 11 [1,0,0,7,10,2,4,0,9,5,3] [] [] t86962 = true := by
  decide +kernel
def t86961 : CertTree := (.conflictDup 2 4 8 11)
theorem t86961_ok : checkTreeNode 12 85 11 [1,0,10,7,0,2,4,0,9,5,3] [] [] t86961 = true := by
  decide +kernel
def t86960 : CertTree := (.advance 0 2 t123993)
theorem t86960_ok : checkTreeNode 12 85 11 [1,10,0,7,0,2,4,0,9,5,3] [] [] t86960 = true := by
  dsimp only [t86960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123993_ok]
  decide +kernel
def t86959 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t86959_ok : checkTreeNode 12 85 11 [1,0,0,7,0,2,4,0,9,5,3] [10] [] t86959 = true := by
  decide +kernel
def t86958 : CertTree := (.branch false t123989 [(1,t123990),(4,t123991),(7,t123992)])
theorem t86958_ok : checkTreeNode 12 85 11 [1,0,9,7,0,2,4,0,10,5,3] [] [] t86958 = true := by
  dsimp only [t86958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123989_ok,t123990_ok,t123991_ok,t123992_ok]
  decide +kernel
def t86957 : CertTree := (.conflictDup 2 4 5 8)
theorem t86957_ok : checkTreeNode 12 85 11 [1,0,9,7,0,2,4,10,0,5,3] [] [] t86957 = true := by
  decide +kernel
def t86956 : CertTree := (.conflictDup 2 4 4 7)
theorem t86956_ok : checkTreeNode 12 85 11 [1,0,9,7,10,2,4,0,0,5,3] [] [] t86956 = true := by
  decide +kernel
def t86955 : CertTree := (.advance 0 2 t123988)
theorem t86955_ok : checkTreeNode 12 85 11 [1,10,9,7,0,2,4,0,0,5,3] [] [] t86955 = true := by
  dsimp only [t86955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123988_ok]
  decide +kernel
def t86954 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t86954_ok : checkTreeNode 12 85 11 [1,0,9,7,0,2,4,0,0,5,3] [10] [] t86954 = true := by
  decide +kernel
def t86953 : CertTree := (.branch false t123983 [(2,t123984),(4,t123985),(7,t123986),(8,t123987)])
theorem t86953_ok : checkTreeNode 12 85 11 [1,9,0,7,0,2,4,0,0,5,3] [] [] t86953 = true := by
  dsimp only [t86953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123983_ok,t123984_ok,t123985_ok,t123986_ok,t123987_ok]
  decide +kernel
def t86952 : CertTree := (.conflictDup 6 8 8 10)
theorem t86952_ok : checkTreeNode 12 85 11 [1,0,7,0,0,2,4,10,9,5,3] [] [] t86952 = true := by
  decide +kernel
def t86951 : CertTree := (.dual 10006 [(417,p 0x2e5a0e2d0616829120831e3882),(2500,p 0x421010840a1082)] [])
theorem t86951_ok : checkTreeNode 12 85 11 [1,0,7,0,10,2,4,0,9,5,3] [] [] t86951 = true := by
  decide +kernel
def t86950 : CertTree := (.conflictDup 2 4 8 11)
theorem t86950_ok : checkTreeNode 12 85 11 [1,0,7,10,0,2,4,0,9,5,3] [] [] t86950 = true := by
  decide +kernel
def t86949 : CertTree := (.conflictDup 1 3 8 11)
theorem t86949_ok : checkTreeNode 12 85 11 [1,10,7,0,0,2,4,0,9,5,3] [] [] t86949 = true := by
  decide +kernel
def t86948 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t86948_ok : checkTreeNode 12 85 11 [1,0,7,0,0,2,4,0,9,5,3] [10] [] t86948 = true := by
  decide +kernel
def t86947 : CertTree := (.branch false t123979 [(1,t123980),(4,t123981),(7,t123982)])
theorem t86947_ok : checkTreeNode 12 85 11 [1,0,7,9,0,2,4,0,10,5,3] [] [] t86947 = true := by
  dsimp only [t86947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123979_ok,t123980_ok,t123981_ok,t123982_ok]
  decide +kernel
def t86946 : CertTree := (.conflictDup 2 4 5 8)
theorem t86946_ok : checkTreeNode 12 85 11 [1,0,7,9,0,2,4,10,0,5,3] [] [] t86946 = true := by
  decide +kernel
def t86945 : CertTree := (.conflictDup 2 4 4 7)
theorem t86945_ok : checkTreeNode 12 85 11 [1,0,7,9,10,2,4,0,0,5,3] [] [] t86945 = true := by
  decide +kernel
def t86944 : CertTree := (.advance 0 2 t123978)
theorem t86944_ok : checkTreeNode 12 85 11 [1,10,7,9,0,2,4,0,0,5,3] [] [] t86944 = true := by
  dsimp only [t86944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123978_ok]
  decide +kernel
def t86943 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t86943_ok : checkTreeNode 12 85 11 [1,0,7,9,0,2,4,0,0,5,3] [10] [] t86943 = true := by
  decide +kernel
def t86942 : CertTree := (.conflictDup 1 3 8 10)
theorem t86942_ok : checkTreeNode 12 85 11 [1,8,7,0,0,2,4,0,5,10,3] [] [] t86942 = true := by
  decide +kernel
def t86941 : CertTree := (.conflictDup 1 3 7 9)
theorem t86941_ok : checkTreeNode 12 85 11 [1,8,7,0,0,2,4,10,5,0,3] [] [] t86941 = true := by
  decide +kernel
def t86940 : CertTree := (.conflictDup 0 3 4 7)
theorem t86940_ok : checkTreeNode 12 85 11 [1,8,7,0,10,2,4,0,5,0,3] [] [] t86940 = true := by
  decide +kernel
def t86939 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t86939_ok : checkTreeNode 12 85 11 [1,8,7,10,0,2,4,0,5,0,3] [] [] t86939 = true := by
  decide +kernel
def t86938 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t86938_ok : checkTreeNode 12 85 11 [1,8,7,0,0,2,4,0,5,0,3] [10] [] t86938 = true := by
  decide +kernel
def t86937 : CertTree := (.conflictDup 6 8 8 10)
theorem t86937_ok : checkTreeNode 12 85 11 [1,7,0,0,0,2,4,10,5,9,3] [] [] t86937 = true := by
  decide +kernel
def t86936 : CertTree := (.conflictDup 4 6 9 11)
theorem t86936_ok : checkTreeNode 12 85 11 [1,7,0,0,10,2,4,0,5,9,3] [] [] t86936 = true := by
  decide +kernel
def t86935 : CertTree := (.branch false t123974 [(2,t123975),(4,t123976),(7,t123977)])
theorem t86935_ok : checkTreeNode 12 85 11 [1,7,0,10,0,2,4,0,5,9,3] [] [] t86935 = true := by
  dsimp only [t86935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123974_ok,t123975_ok,t123976_ok,t123977_ok]
  decide +kernel
def t86934 : CertTree := (.conflictDup 1 3 8 11)
theorem t86934_ok : checkTreeNode 12 85 11 [1,7,10,0,0,2,4,0,5,9,3] [] [] t86934 = true := by
  decide +kernel
def t86933 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86933_ok : checkTreeNode 12 85 11 [1,7,0,0,0,2,4,0,5,9,3] [10] [] t86933 = true := by
  decide +kernel
def t86932 : CertTree := (.branch false t123970 [(3,t123971),(4,t123972),(7,t123973)])
theorem t86932_ok : checkTreeNode 12 85 11 [1,7,9,0,0,2,4,0,5,10,3] [] [] t86932 = true := by
  dsimp only [t86932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123970_ok,t123971_ok,t123972_ok,t123973_ok]
  decide +kernel
def t86931 : CertTree := (.conflictDup 1 3 5 8)
theorem t86931_ok : checkTreeNode 12 85 11 [1,7,9,0,0,2,4,10,5,0,3] [] [] t86931 = true := by
  decide +kernel
def t86930 : CertTree := (.conflictDup 1 3 4 7)
theorem t86930_ok : checkTreeNode 12 85 11 [1,7,9,0,10,2,4,0,5,0,3] [] [] t86930 = true := by
  decide +kernel
def t86929 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t86929_ok : checkTreeNode 12 85 11 [1,7,9,10,0,2,4,0,5,0,3] [] [] t86929 = true := by
  decide +kernel
def t86928 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t86928_ok : checkTreeNode 12 85 11 [1,7,9,0,0,2,4,0,5,0,3] [10] [] t86928 = true := by
  decide +kernel
def t86927 : CertTree := (.branch false t123966 [(1,t123967),(4,t123968),(7,t123969)])
theorem t86927_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,4,0,8,7,3] [] [] t86927 = true := by
  dsimp only [t86927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123966_ok,t123967_ok,t123968_ok,t123969_ok]
  decide +kernel
def t86926 : CertTree := (.branch false t123962 [(1,t123963),(4,t123964),(7,t123965)])
theorem t86926_ok : checkTreeNode 12 85 11 [1,0,5,8,0,2,4,0,9,7,3] [] [] t86926 = true := by
  dsimp only [t86926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123962_ok,t123963_ok,t123964_ok,t123965_ok]
  decide +kernel
def t86925 : CertTree := (.conflictDup 2 4 6 8)
theorem t86925_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,4,10,7,8,3] [] [] t86925 = true := by
  decide +kernel
def t86924 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t86924_ok : checkTreeNode 12 85 11 [1,0,5,9,10,2,4,0,7,8,3] [] [] t86924 = true := by
  decide +kernel
def t86923 : CertTree := (.conflictDup 0 2 9 11)
theorem t86923_ok : checkTreeNode 12 85 11 [1,10,5,9,0,2,4,0,7,8,3] [] [] t86923 = true := by
  decide +kernel
def t86922 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t86922_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,4,0,7,8,3] [10] [] t86922 = true := by
  decide +kernel
def t51023 : CertTree := (.branch false t86959 [(1,t86960),(2,t86961),(4,t86962),(7,t86963)])
theorem t51023_ok : checkTreeNode 12 85 10 [1,0,0,7,0,2,4,0,9,5,3] [] [] t51023 = true := by
  dsimp only [t51023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86959_ok,t86960_ok,t86961_ok,t86962_ok,t86963_ok]
  decide +kernel
def t51022 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829089e3882),(625,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t51022_ok : checkTreeNode 12 85 10 [1,0,0,7,0,2,4,9,0,5,3] [] [] t51022 = true := by
  decide +kernel
def t51021 : CertTree := (.dual 9993 [(370,p 0xbae5a0e2d0616828b41089e3882),(1111,p 0x1744841c38e1882)] [])
theorem t51021_ok : checkTreeNode 12 85 10 [1,0,0,7,9,2,4,0,0,5,3] [] [] t51021 = true := by
  decide +kernel
def t51020 : CertTree := (.branch false t86954 [(1,t86955),(4,t86956),(7,t86957),(8,t86958)])
theorem t51020_ok : checkTreeNode 12 85 10 [1,0,9,7,0,2,4,0,0,5,3] [] [] t51020 = true := by
  dsimp only [t51020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86954_ok,t86955_ok,t86956_ok,t86957_ok,t86958_ok]
  decide +kernel
def t51019 : CertTree := (.advance 0 2 t86953)
theorem t51019_ok : checkTreeNode 12 85 10 [1,9,0,7,0,2,4,0,0,5,3] [] [] t51019 = true := by
  dsimp only [t51019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86953_ok]
  decide +kernel
def t51018 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t51018_ok : checkTreeNode 12 85 10 [1,0,0,7,0,2,4,0,0,5,3] [9] [] t51018 = true := by
  decide +kernel
def t51017 : CertTree := (.branch false t86948 [(1,t86949),(3,t86950),(4,t86951),(7,t86952)])
theorem t51017_ok : checkTreeNode 12 85 10 [1,0,7,0,0,2,4,0,9,5,3] [] [] t51017 = true := by
  dsimp only [t51017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86948_ok,t86949_ok,t86950_ok,t86951_ok,t86952_ok]
  decide +kernel
def t51016 : CertTree := (.dual 9998 [(161,p 0xb96940b49c5a4c4511c831a3082),(484,p 0xb96940b49c524c44f1c83122082),(1371,p 0x525234910830e1882)] [])
theorem t51016_ok : checkTreeNode 12 85 10 [1,0,7,0,0,2,4,9,0,5,3] [] [] t51016 = true := by
  decide +kernel
def t51015 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d0616829120831e3882),(2,p 0x2a421010840e1882)] [])
theorem t51015_ok : checkTreeNode 12 85 10 [1,0,7,0,9,2,4,0,0,5,3] [] [] t51015 = true := by
  decide +kernel
def t51014 : CertTree := (.branch false t86943 [(1,t86944),(4,t86945),(7,t86946),(8,t86947)])
theorem t51014_ok : checkTreeNode 12 85 10 [1,0,7,9,0,2,4,0,0,5,3] [] [] t51014 = true := by
  dsimp only [t51014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86943_ok,t86944_ok,t86945_ok,t86946_ok,t86947_ok]
  decide +kernel
def t51013 : CertTree := (.dual 3 [(1,p 0x2e89083884187922106)] [])
theorem t51013_ok : checkTreeNode 12 85 10 [1,9,7,0,0,2,4,0,0,5,3] [] [] t51013 = true := by
  decide +kernel
def t51012 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t51012_ok : checkTreeNode 12 85 10 [1,0,7,0,0,2,4,0,0,5,3] [9] [] t51012 = true := by
  decide +kernel
def t51011 : CertTree := (.conflictDup 6 8 8 10)
theorem t51011_ok : checkTreeNode 12 85 10 [1,0,7,0,0,2,4,9,5,8,3] [] [] t51011 = true := by
  decide +kernel
def t51010 : CertTree := (.conflictDup 4 6 9 11)
theorem t51010_ok : checkTreeNode 12 85 10 [1,0,7,0,9,2,4,0,5,8,3] [] [] t51010 = true := by
  decide +kernel
def t51009 : CertTree := (.conflictDup 2 4 8 11)
theorem t51009_ok : checkTreeNode 12 85 10 [1,0,7,9,0,2,4,0,5,8,3] [] [] t51009 = true := by
  decide +kernel
def t51008 : CertTree := (.conflictDup 1 3 8 11)
theorem t51008_ok : checkTreeNode 12 85 10 [1,9,7,0,0,2,4,0,5,8,3] [] [] t51008 = true := by
  decide +kernel
def t51007 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t51007_ok : checkTreeNode 12 85 10 [1,0,7,0,0,2,4,0,5,8,3] [9] [] t51007 = true := by
  decide +kernel
def t51006 : CertTree := (.branch false t86938 [(3,t86939),(4,t86940),(7,t86941),(9,t86942)])
theorem t51006_ok : checkTreeNode 12 85 10 [1,8,7,0,0,2,4,0,5,0,3] [] [] t51006 = true := by
  dsimp only [t51006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86938_ok,t86939_ok,t86940_ok,t86941_ok,t86942_ok]
  decide +kernel
def t51005 : CertTree := (.branch false t86933 [(2,t86934),(3,t86935),(4,t86936),(7,t86937)])
theorem t51005_ok : checkTreeNode 12 85 10 [1,7,0,0,0,2,4,0,5,9,3] [] [] t51005 = true := by
  dsimp only [t51005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86933_ok,t86934_ok,t86935_ok,t86936_ok,t86937_ok]
  decide +kernel
def t51004 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t51004_ok : checkTreeNode 12 85 10 [1,7,0,0,0,2,4,9,5,0,3] [] [] t51004 = true := by
  decide +kernel
def t51003 : CertTree := (.dual 10003 [(513,p 0x172d492e5a0e2d061282913c718838c2),(256,p 0xb96a493250710830b1c318818c2),(257,p 0x5cb524890838b1c318818c2),(256,p 0x5cb52489083891c318818c2)] [])
theorem t51003_ok : checkTreeNode 12 85 10 [1,7,0,0,9,2,4,0,5,0,3] [] [] t51003 = true := by
  decide +kernel
def t51002 : CertTree := (.dual 10002 [(278,p 0x172d492e5a0e2d062641483c718838c2),(833,p 0x172d492a4a0e25061e394824418820c2),(833,p 0xa52818c6)] [])
theorem t51002_ok : checkTreeNode 12 85 10 [1,7,0,9,0,2,4,0,5,0,3] [] [] t51002 = true := by
  decide +kernel
def t51001 : CertTree := (.branch false t86928 [(3,t86929),(4,t86930),(7,t86931),(9,t86932)])
theorem t51001_ok : checkTreeNode 12 85 10 [1,7,9,0,0,2,4,0,5,0,3] [] [] t51001 = true := by
  dsimp only [t51001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86928_ok,t86929_ok,t86930_ok,t86931_ok,t86932_ok]
  decide +kernel
def t51000 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t51000_ok : checkTreeNode 12 85 10 [1,7,0,0,0,2,4,0,5,0,3] [9] [] t51000 = true := by
  decide +kernel
def t50999 : CertTree := (.conflictDup 5 8 8 10)
theorem t50999_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,4,9,8,7,3] [] [] t50999 = true := by
  decide +kernel
def t50998 : CertTree := (.conflictDup 4 7 8 10)
theorem t50998_ok : checkTreeNode 12 85 10 [1,0,5,0,9,2,4,0,8,7,3] [] [] t50998 = true := by
  decide +kernel
def t50997 : CertTree := (.advance 9 11 t86927)
theorem t50997_ok : checkTreeNode 12 85 10 [1,0,5,9,0,2,4,0,8,7,3] [] [] t50997 = true := by
  dsimp only [t50997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86927_ok]
  decide +kernel
def t50996 : CertTree := (.conflictDup 0 2 9 11)
theorem t50996_ok : checkTreeNode 12 85 10 [1,9,5,0,0,2,4,0,8,7,3] [] [] t50996 = true := by
  decide +kernel
def t50995 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t50995_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,4,0,8,7,3] [9] [] t50995 = true := by
  decide +kernel
def t50994 : CertTree := (.advance 9 11 t86926)
theorem t50994_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,4,0,9,7,3] [] [] t50994 = true := by
  dsimp only [t50994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86926_ok]
  decide +kernel
def t50993 : CertTree := (.conflictDup 2 4 6 8)
theorem t50993_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,4,9,0,7,3] [] [] t50993 = true := by
  decide +kernel
def t50992 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t50992_ok : checkTreeNode 12 85 10 [1,0,5,8,9,2,4,0,0,7,3] [] [] t50992 = true := by
  decide +kernel
def t50991 : CertTree := (.conflictDup 0 2 9 11)
theorem t50991_ok : checkTreeNode 12 85 10 [1,9,5,8,0,2,4,0,0,7,3] [] [] t50991 = true := by
  decide +kernel
def t50990 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t50990_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,4,0,0,7,3] [9] [] t50990 = true := by
  decide +kernel
def t50989 : CertTree := (.conflictDup 5 8 8 10)
theorem t50989_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,4,9,7,8,3] [] [] t50989 = true := by
  decide +kernel
def t50988 : CertTree := (.conflictDup 4 6 9 11)
theorem t50988_ok : checkTreeNode 12 85 10 [1,0,5,0,9,2,4,0,7,8,3] [] [] t50988 = true := by
  decide +kernel
def t50987 : CertTree := (.branch false t86922 [(1,t86923),(4,t86924),(7,t86925)])
theorem t50987_ok : checkTreeNode 12 85 10 [1,0,5,9,0,2,4,0,7,8,3] [] [] t50987 = true := by
  dsimp only [t50987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86922_ok,t86923_ok,t86924_ok,t86925_ok]
  decide +kernel
def t50986 : CertTree := (.conflictDup 0 3 8 10)
theorem t50986_ok : checkTreeNode 12 85 10 [1,9,5,0,0,2,4,0,7,8,3] [] [] t50986 = true := by
  decide +kernel
def t50985 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t50985_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,4,0,7,8,3] [9] [] t50985 = true := by
  decide +kernel
def t26678 : CertTree := (.branch false t51018 [(1,t51019),(2,t51020),(4,t51021),(7,t51022),(8,t51023)])
theorem t26678_ok : checkTreeNode 12 85 9 [1,0,0,7,0,2,4,0,0,5,3] [] [] t26678 = true := by
  dsimp only [t26678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51018_ok,t51019_ok,t51020_ok,t51021_ok,t51022_ok,t51023_ok]
  decide +kernel
def t26677 : CertTree := (.branch false t51012 [(1,t51013),(3,t51014),(4,t51015),(7,t51016),(8,t51017)])
theorem t26677_ok : checkTreeNode 12 85 9 [1,0,7,0,0,2,4,0,0,5,3] [] [] t26677 = true := by
  dsimp only [t26677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51012_ok,t51013_ok,t51014_ok,t51015_ok,t51016_ok,t51017_ok]
  decide +kernel
def t26676 : CertTree := (.branch false t51007 [(1,t51008),(3,t51009),(4,t51010),(7,t51011)])
theorem t26676_ok : checkTreeNode 12 85 9 [1,0,7,0,0,2,4,0,5,8,3] [] [] t26676 = true := by
  dsimp only [t26676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51007_ok,t51008_ok,t51009_ok,t51010_ok,t51011_ok]
  decide +kernel
def t26675 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t26675_ok : checkTreeNode 12 85 9 [1,0,7,0,0,2,4,8,5,0,3] [] [] t26675 = true := by
  decide +kernel
def t26674 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26674_ok : checkTreeNode 12 85 9 [1,0,7,0,8,2,4,0,5,0,3] [] [] t26674 = true := by
  decide +kernel
def t26673 : CertTree := (.dual 20 [(1,p 0x172d492a4a0e25061e394818a3122082),(1,p 0x172d492a4a0e25061e314814a3122082),(1,p 0x172d49264a0e25061e314814a3122082),(1,p 0x2d4a0a1082)] [])
theorem t26673_ok : checkTreeNode 12 85 9 [1,0,7,8,0,2,4,0,5,0,3] [] [] t26673 = true := by
  decide +kernel
def t26672 : CertTree := (.advance 0 2 t51006)
theorem t26672_ok : checkTreeNode 12 85 9 [1,8,7,0,0,2,4,0,5,0,3] [] [] t26672 = true := by
  dsimp only [t26672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51006_ok]
  decide +kernel
def t26671 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t26671_ok : checkTreeNode 12 85 9 [1,0,7,0,0,2,4,0,5,0,3] [8] [] t26671 = true := by
  decide +kernel
def t26670 : CertTree := (.branch false t51000 [(2,t51001),(3,t51002),(4,t51003),(7,t51004),(9,t51005)])
theorem t26670_ok : checkTreeNode 12 85 9 [1,7,0,0,0,2,4,0,5,0,3] [] [] t26670 = true := by
  dsimp only [t26670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51000_ok,t51001_ok,t51002_ok,t51003_ok,t51004_ok,t51005_ok]
  decide +kernel
def t26669 : CertTree := (.branch false t50995 [(1,t50996),(3,t50997),(4,t50998),(7,t50999)])
theorem t26669_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,4,0,8,7,3] [] [] t26669 = true := by
  dsimp only [t26669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50995_ok,t50996_ok,t50997_ok,t50998_ok,t50999_ok]
  decide +kernel
def t26668 : CertTree := (.dual 9998 [(208,p 0xb96940b49c5a4c44f1883122082),(625,p 0xb96940a49c524c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t26668_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,4,8,0,7,3] [] [] t26668 = true := by
  decide +kernel
def t26667 : CertTree := (.conflictDup 4 6 9 11)
theorem t26667_ok : checkTreeNode 12 85 9 [1,0,5,0,8,2,4,0,0,7,3] [] [] t26667 = true := by
  decide +kernel
def t26666 : CertTree := (.branch false t50990 [(1,t50991),(4,t50992),(7,t50993),(8,t50994)])
theorem t26666_ok : checkTreeNode 12 85 9 [1,0,5,8,0,2,4,0,0,7,3] [] [] t26666 = true := by
  dsimp only [t26666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50990_ok,t50991_ok,t50992_ok,t50993_ok,t50994_ok]
  decide +kernel
def t26665 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t26665_ok : checkTreeNode 12 85 9 [1,8,5,0,0,2,4,0,0,7,3] [] [] t26665 = true := by
  decide +kernel
def t26664 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t26664_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,4,0,0,7,3] [8] [] t26664 = true := by
  decide +kernel
def t26663 : CertTree := (.branch false t50985 [(1,t50986),(3,t50987),(4,t50988),(7,t50989)])
theorem t26663_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,4,0,7,8,3] [] [] t26663 = true := by
  dsimp only [t26663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50985_ok,t50986_ok,t50987_ok,t50988_ok,t50989_ok]
  decide +kernel
def t26662 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t26662_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,4,8,7,0,3] [] [] t26662 = true := by
  decide +kernel
def t26661 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26661_ok : checkTreeNode 12 85 9 [1,0,5,0,8,2,4,0,7,0,3] [] [] t26661 = true := by
  decide +kernel
def t26660 : CertTree := (.dual 20 [(1,p 0x172d492a4a0e25061e394818a3122082),(1,p 0x172d492a4a0e25061e314814a3122082),(1,p 0x172d49264a0e25061e314814a3122082),(1,p 0x2d4a0a1082)] [])
theorem t26660_ok : checkTreeNode 12 85 9 [1,0,5,8,0,2,4,0,7,0,3] [] [] t26660 = true := by
  decide +kernel
def t26659 : CertTree := (.dual 9998 [(135,p 0x172d492e5a0e2d062678e41862083102),(946,p 0x172d49264a0e25061e68841842082102),(405,p 0x5cb52499083884187922106),(406,p 0xb96a4884207922106),(405,p 0xb96a4884206922106)] [])
theorem t26659_ok : checkTreeNode 12 85 9 [1,8,5,0,0,2,4,0,7,0,3] [] [] t26659 = true := by
  decide +kernel
def t26658 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t26658_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,4,0,7,0,3] [8] [] t26658 = true := by
  decide +kernel
def t13266 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(238,p 0x890838841879248e1882),(2143,p 0x59238a1082),(238,p 0x1238a1082)] [])
theorem t13266_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,0,7,5,3] [] [] t13266 = true := by
  decide +kernel
def t13265 : CertTree := (.dual 10000 [(625,p 0x172d2816938b4988a27922082),(833,p 0xb4a469638e1882),(625,p 0x59238a1082),(209,p 0x1238a1082),(625,p 0x10840a1082)] [])
theorem t13265_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,7,0,5,3] [] [] t13265 = true := by
  decide +kernel
def t13264 : CertTree := (.dual 10006 [(385,p 0x175cb41c5a0c2d052a79e3882),(1153,p 0x5d121071638e1882),(385,p 0x421010840a1082)] [])
theorem t13264_ok : checkTreeNode 12 85 8 [1,0,0,0,7,2,4,0,0,5,3] [] [] t13264 = true := by
  decide +kernel
def t13263 : CertTree := (.advance 9 11 t26678)
theorem t13263_ok : checkTreeNode 12 85 8 [1,0,0,7,0,2,4,0,0,5,3] [] [] t13263 = true := by
  dsimp only [t13263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26678_ok]
  decide +kernel
def t13262 : CertTree := (.advance 9 11 t26677)
theorem t13262_ok : checkTreeNode 12 85 8 [1,0,7,0,0,2,4,0,0,5,3] [] [] t13262 = true := by
  dsimp only [t13262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26677_ok]
  decide +kernel
def t13261 : CertTree := (.conflictDup 0 2 9 11)
theorem t13261_ok : checkTreeNode 12 85 8 [1,7,0,0,0,2,4,0,0,5,3] [] [] t13261 = true := by
  decide +kernel
def t13260 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t13260_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,0,0,5,3] [7] [] t13260 = true := by
  decide +kernel
def t13259 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(238,p 0x890838841879248e1882),(2143,p 0x59238a1082),(238,p 0x1238a1082)] [])
theorem t13259_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,0,5,7,3] [] [] t13259 = true := by
  decide +kernel
def t13258 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t13258_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,7,5,0,3] [] [] t13258 = true := by
  decide +kernel
def t13257 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0xb96a49121071638e1882)] [])
theorem t13257_ok : checkTreeNode 12 85 8 [1,0,0,0,7,2,4,0,5,0,3] [] [] t13257 = true := by
  decide +kernel
def t13256 : CertTree := (.dual 10002 [(278,p 0x2e5a925cb41c5a0c4c829079e3882),(833,p 0x2e5a9254941c4a0c3c72904922082),(833,p 0x5ca52438a1082)] [])
theorem t13256_ok : checkTreeNode 12 85 8 [1,0,0,7,0,2,4,0,5,0,3] [] [] t13256 = true := by
  decide +kernel
def t13255 : CertTree := (.branch false t26671 [(1,t26672),(3,t26673),(4,t26674),(7,t26675),(9,t26676)])
theorem t13255_ok : checkTreeNode 12 85 8 [1,0,7,0,0,2,4,0,5,0,3] [] [] t13255 = true := by
  dsimp only [t13255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26671_ok,t26672_ok,t26673_ok,t26674_ok,t26675_ok,t26676_ok]
  decide +kernel
def t13254 : CertTree := (.advance 0 2 t26670)
theorem t13254_ok : checkTreeNode 12 85 8 [1,7,0,0,0,2,4,0,5,0,3] [] [] t13254 = true := by
  dsimp only [t13254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26670_ok]
  decide +kernel
def t13253 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13253_ok : checkTreeNode 12 85 8 [1,0,0,0,0,2,4,0,5,0,3] [7] [] t13253 = true := by
  decide +kernel
def t13252 : CertTree := (.branch false t26664 [(1,t26665),(3,t26666),(4,t26667),(7,t26668),(8,t26669)])
theorem t13252_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,4,0,0,7,3] [] [] t13252 = true := by
  dsimp only [t13252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26664_ok,t26665_ok,t26666_ok,t26667_ok,t26668_ok,t26669_ok]
  decide +kernel
def t13251 : CertTree := (.branch false t26658 [(1,t26659),(3,t26660),(4,t26661),(7,t26662),(9,t26663)])
theorem t13251_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,4,0,7,0,3] [] [] t13251 = true := by
  dsimp only [t13251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26658_ok,t26659_ok,t26660_ok,t26661_ok,t26662_ok,t26663_ok]
  decide +kernel
def t13250 : CertTree := (.dual 10005 [(278,p 0x2eb96940b49c5a4c4d120831e3882),(278,p 0x2eb96940b49c524c44f1883122082),(425,p 0x2eb94940949c4a4c3c910830e1882),(352,p 0x2e4a522c910830e1882),(593,p 0x16a50b10840a1082),(352,p 0x5a9410840a1082)] [])
theorem t13250_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,4,7,0,0,3] [] [] t13250 = true := by
  decide +kernel
def t13249 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0614829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t13249_ok : checkTreeNode 12 85 8 [1,0,5,0,7,2,4,0,0,0,3] [] [] t13249 = true := by
  decide +kernel
def t13248 : CertTree := (.dual 50 [(2,p 0x2ebae5a0e2d062239481ca3122082),(6,p 0x175d3210710830f18a4122082),(1,p 0x1725290a1082),(1,p 0x2a4a52)] [])
theorem t13248_ok : checkTreeNode 12 85 8 [1,0,5,7,0,2,4,0,0,0,3] [] [] t13248 = true := by
  decide +kernel
def t13247 : CertTree := (.dual 10002 [(230,p 0x2ebae5a0e2d062278e41872083902),(575,p 0x2eba6420e21061e58841842082102),(344,p 0x2eba6420e21061e48841842082102),(575,p 0xbae99083884187922106),(345,p 0xbae89083884187922106),(115,p 0x5ca4a46922106)] [])
theorem t13247_ok : checkTreeNode 12 85 8 [1,7,5,0,0,2,4,0,0,0,3] [] [] t13247 = true := by
  decide +kernel
def t13246 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13246_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,4,0,0,0,3] [7] [] t13246 = true := by
  decide +kernel
def t5852 : CertTree := (.branch false t13260 [(1,t13261),(2,t13262),(3,t13263),(4,t13264),(7,t13265),(8,t13266)])
theorem t5852_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,4,0,0,5,3] [] [] t5852 = true := by
  dsimp only [t5852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13260_ok,t13261_ok,t13262_ok,t13263_ok,t13264_ok,t13265_ok,t13266_ok]
  decide +kernel
def t5851 : CertTree := (.branch false t13253 [(1,t13254),(2,t13255),(3,t13256),(4,t13257),(7,t13258),(9,t13259)])
theorem t5851_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,4,0,5,0,3] [] [] t5851 = true := by
  dsimp only [t5851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13253_ok,t13254_ok,t13255_ok,t13256_ok,t13257_ok,t13258_ok,t13259_ok]
  decide +kernel
def t5850 : CertTree := (.branch false t13246 [(1,t13247),(3,t13248),(4,t13249),(7,t13250),(8,t13251),(9,t13252)])
theorem t5850_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,4,0,0,0,3] [] [] t5850 = true := by
  dsimp only [t5850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13246_ok,t13247_ok,t13248_ok,t13249_ok,t13250_ok,t13251_ok,t13252_ok]
  decide +kernel
def t2160 : CertTree := (.advance 5 7 t5852)
theorem t2160_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,0,0,5,3] [] [] t2160 = true := by
  dsimp only [t2160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5852_ok]
  decide +kernel
def t2159 : CertTree := (.advance 5 7 t5851)
theorem t2159_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,0,5,0,3] [] [] t2159 = true := by
  dsimp only [t2159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5851_ok]
  decide +kernel
def t2158 : CertTree := (.dual 10002 [(174,p 0x5d72d2816938b4989a289e3882),(283,p 0x5d72d2816938b49889e6922082),(608,p 0x5d729281293894988964922082),(87,p 0x5c94a459248e1882),(1022,p 0x16a50b10840a1082),(87,p 0x5a9410840a1082)] [])
theorem t2158_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,5,0,0,3] [] [] t2158 = true := by
  decide +kernel
def t2157 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2157_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,4,0,0,0,3] [] [] t2157 = true := by
  decide +kernel
def t2156 : CertTree := (.dual 9998 [(476,p 0x5d75cb41c5a0c44829079a3082),(476,p 0x5d754941c4a0c3c72904922082),(953,p 0x5c94a438a1082),(238,p 0x294a0a1082),(714,p 0x5294)] [])
theorem t2156_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,4,0,0,0,3] [] [] t2156 = true := by
  decide +kernel
def t2155 : CertTree := (.advance 5 7 t5850)
theorem t2155_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,4,0,0,0,3] [] [] t2155 = true := by
  dsimp only [t2155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5850_ok]
  decide +kernel
def t2154 : CertTree := (.conflictDup 0 2 5 7)
theorem t2154_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,4,0,0,0,3] [] [] t2154 = true := by
  decide +kernel
def t2153 : CertTree := (.dual 48 [(2,p 0xbaeb96838941889e6962882),(1,p 0xbaeb92838841879a5922082),(2,p 0xbaeb90838841879a4922082),(3,p 0x5d744841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t2153_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,4,0,0,0,3] [5] [] t2153 = true := by
  decide +kernel
def t643 : CertTree := (.dual 10000 [(714,p 0x175cb524b96839320c51e6962882),(357,p 0x175cb524992838f1cc51648e1882),(358,p 0x175cb524890838f1cc51648e1882),(714,p 0x17294a0a1082),(714,p 0x2e5294)] [])
theorem t643_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,2,0,4,0,0] [] [] t643 = true := by
  decide +kernel
def t642 : CertTree := (.dual 10002 [(881,p 0x175d72d2816939320c51e6962882),(103,p 0x175d72d2816939120c51648e1882),(95,p 0xbae4a5244831438e1882),(165,p 0x175c94a438e1882)] [])
theorem t642_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,2,4,0,0,0] [] [] t642 = true := by
  decide +kernel
def t641 : CertTree := (.dual 10005 [(110,p 0x175d75cb41c5a0c29052689e3882),(74,p 0x175d75cb41c5a0c29052679e3882),(111,p 0x175d75cb41c5a0c29052279e3882),(92,p 0x175d75cb41c5a0c21051e6922082),(129,p 0xbaebae520e29061e4922082),(792,p 0xbaeba2420e2106124921882),(128,p 0x2ebaa421010840a1082),(332,p 0xbae525210840a1082),(129,p 0x2e5a9410840a1082),(3609,p 0x5ad6)] [])
theorem t641_ok : checkTreeNode 12 85 5 [1,0,0,0,3,4,2,0,0,0,0] [] [] t641 = true := by
  decide +kernel
def t640 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c88e62873105922082),(477,p 0x175d74c941c88e62873105922082),(1428,p 0x5ca5281084)] [])
theorem t640_ok : checkTreeNode 12 85 5 [1,0,0,4,3,0,2,0,0,0,0] [] [] t640 = true := by
  decide +kernel
def t639 : CertTree := (.dual 10003 [(667,p 0x175d75cb41c990628f1883162882),(500,p 0x175d74c941c78e628b14830e1882),(166,p 0x175d744841c78e628b14830e1882),(167,p 0x2ebaa890838f1cc50e1882),(667,p 0x17294a0a1082),(833,p 0x2e5294)] [])
theorem t639_ok : checkTreeNode 12 85 5 [1,0,4,0,3,0,2,0,0,0,0] [] [] t639 = true := by
  decide +kernel
def t638 : CertTree := (.dual 10000 [(833,p 0x175d75cb41c890628f2c518828c2),(834,p 0x175d744841c78e628b1c318818c2),(3333,p 0x5ad6)] [])
theorem t638_ok : checkTreeNode 12 85 5 [1,4,0,0,3,0,2,0,0,0,0] [] [] t638 = true := by
  decide +kernel
def t637 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839320c51e6962882),(1,p 0x2ebaeb9283911cc51a5922082),(2,p 0x2ebaeb9083911cc51a4922082),(3,p 0x2ebae890838f18c51638e1882),(1,p 0xb96a508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t637_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,2,0,0,0,0] [4] [] t637 = true := by
  decide +kernel
def t614 : CertTree := (.branch false t2153 [(1,t2154),(2,t2155),(3,t2156),(4,t2157),(7,t2158),(8,t2159),(9,t2160)])
theorem t614_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,4,0,0,0,3] [] [] t614 = true := by
  dsimp only [t614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2153_ok,t2154_ok,t2155_ok,t2156_ok,t2157_ok,t2158_ok,t2159_ok,t2160_ok]
  decide +kernel
end Pure12L85
