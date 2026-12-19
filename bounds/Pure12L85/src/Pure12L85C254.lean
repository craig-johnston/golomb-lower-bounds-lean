import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208826 : CertTree := (.conflictDup 2 4 8 11)
theorem t208826_ok : checkTreeNode 12 85 16 [1,9,8,13,7,5,11,3,15,2,4] [] [] t208826 = true := by
  decide +kernel
def t208825 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208825_ok : checkTreeNode 12 85 16 [1,9,8,13,7,5,11,3,0,2,4] [15] [] t208825 = true := by
  decide +kernel
def t203490 : CertTree := (.branch false t208825 [(8,t208826)])
theorem t203490_ok : checkTreeNode 12 85 15 [1,9,8,13,7,5,11,3,0,2,4] [] [] t203490 = true := by
  dsimp only [t203490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208825_ok,t208826_ok]
  decide +kernel
def t203489 : CertTree := (.conflictDup 0 3 8 11)
theorem t203489_ok : checkTreeNode 12 85 15 [1,8,11,0,7,5,10,3,14,2,4] [] [] t203489 = true := by
  decide +kernel
def t203488 : CertTree := (.conflictDup 2 4 4 8)
theorem t203488_ok : checkTreeNode 12 85 15 [1,8,11,14,7,5,10,3,0,2,4] [] [] t203488 = true := by
  decide +kernel
def t203487 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203487_ok : checkTreeNode 12 85 15 [1,8,11,0,7,5,10,3,0,2,4] [14] [] t203487 = true := by
  decide +kernel
def t190961 : CertTree := (.conflictDup 5 8 8 11)
theorem t190961_ok : checkTreeNode 12 85 14 [1,9,8,0,7,5,11,3,13,2,4] [] [] t190961 = true := by
  decide +kernel
def t190960 : CertTree := (.advance 6 8 t203490)
theorem t190960_ok : checkTreeNode 12 85 14 [1,9,8,13,7,5,11,3,0,2,4] [] [] t190960 = true := by
  dsimp only [t190960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203490_ok]
  decide +kernel
def t190959 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190959_ok : checkTreeNode 12 85 14 [1,9,8,0,7,5,11,3,0,2,4] [13] [] t190959 = true := by
  decide +kernel
def t190958 : CertTree := (.branch false t203487 [(3,t203488),(8,t203489)])
theorem t190958_ok : checkTreeNode 12 85 14 [1,8,11,0,7,5,10,3,0,2,4] [] [] t190958 = true := by
  dsimp only [t190958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203487_ok,t203488_ok,t203489_ok]
  decide +kernel
def t190957 : CertTree := (.conflictDup 1 3 8 11)
theorem t190957_ok : checkTreeNode 12 85 14 [1,8,11,10,7,5,0,3,13,2,4] [] [] t190957 = true := by
  decide +kernel
def t190956 : CertTree := (.conflictDup 2 4 5 8)
theorem t190956_ok : checkTreeNode 12 85 14 [1,8,11,10,7,5,13,3,0,2,4] [] [] t190956 = true := by
  decide +kernel
def t190955 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190955_ok : checkTreeNode 12 85 14 [1,8,11,10,7,5,0,3,0,2,4] [13] [] t190955 = true := by
  decide +kernel
def t190954 : CertTree := (.conflictDup 0 3 8 11)
theorem t190954_ok : checkTreeNode 12 85 14 [1,10,8,7,0,5,9,3,13,2,4] [] [] t190954 = true := by
  decide +kernel
def t190953 : CertTree := (.conflictDup 1 3 4 6)
theorem t190953_ok : checkTreeNode 12 85 14 [1,10,8,7,13,5,9,3,0,2,4] [] [] t190953 = true := by
  decide +kernel
def t190952 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190952_ok : checkTreeNode 12 85 14 [1,10,8,7,0,5,9,3,0,2,4] [13] [] t190952 = true := by
  decide +kernel
def t190951 : CertTree := (.conflictDup 4 6 8 10)
theorem t190951_ok : checkTreeNode 12 85 14 [1,7,0,11,10,5,9,3,13,2,4] [] [] t190951 = true := by
  decide +kernel
def t190950 : CertTree := (.conflictDup 2 4 4 7)
theorem t190950_ok : checkTreeNode 12 85 14 [1,7,13,11,10,5,9,3,0,2,4] [] [] t190950 = true := by
  decide +kernel
def t190949 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190949_ok : checkTreeNode 12 85 14 [1,7,0,11,10,5,9,3,0,2,4] [13] [] t190949 = true := by
  decide +kernel
def t190948 : CertTree := (.conflictDup 0 3 8 11)
theorem t190948_ok : checkTreeNode 12 85 14 [1,7,11,0,10,5,9,3,13,2,4] [] [] t190948 = true := by
  decide +kernel
def t190947 : CertTree := (.conflictDup 2 4 4 7)
theorem t190947_ok : checkTreeNode 12 85 14 [1,7,11,13,10,5,9,3,0,2,4] [] [] t190947 = true := by
  decide +kernel
def t190946 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190946_ok : checkTreeNode 12 85 14 [1,7,11,0,10,5,9,3,0,2,4] [13] [] t190946 = true := by
  decide +kernel
def t190945 : CertTree := (.conflictDup 4 6 7 9)
theorem t190945_ok : checkTreeNode 12 85 14 [1,7,0,10,11,5,9,3,13,2,4] [] [] t190945 = true := by
  decide +kernel
def t190944 : CertTree := (.conflictDup 0 3 3 5)
theorem t190944_ok : checkTreeNode 12 85 14 [1,7,13,10,11,5,9,3,0,2,4] [] [] t190944 = true := by
  decide +kernel
def t190943 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190943_ok : checkTreeNode 12 85 14 [1,7,0,10,11,5,9,3,0,2,4] [13] [] t190943 = true := by
  decide +kernel
def t190942 : CertTree := (.conflictDup 0 3 8 11)
theorem t190942_ok : checkTreeNode 12 85 14 [1,7,11,10,0,5,9,3,13,2,4] [] [] t190942 = true := by
  decide +kernel
def t190941 : CertTree := (.conflictDup 1 3 4 6)
theorem t190941_ok : checkTreeNode 12 85 14 [1,7,11,10,13,5,9,3,0,2,4] [] [] t190941 = true := by
  decide +kernel
def t190940 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190940_ok : checkTreeNode 12 85 14 [1,7,11,10,0,5,9,3,0,2,4] [13] [] t190940 = true := by
  decide +kernel
def t166036 : CertTree := (.branch false t190959 [(3,t190960),(8,t190961)])
theorem t166036_ok : checkTreeNode 12 85 13 [1,9,8,0,7,5,11,3,0,2,4] [] [] t166036 = true := by
  dsimp only [t166036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190959_ok,t190960_ok,t190961_ok]
  decide +kernel
def t166035 : CertTree := (.advance 6 8 t190958)
theorem t166035_ok : checkTreeNode 12 85 13 [1,8,11,0,7,5,10,3,0,2,4] [] [] t166035 = true := by
  dsimp only [t166035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190958_ok]
  decide +kernel
def t166034 : CertTree := (.branch false t190955 [(6,t190956),(8,t190957)])
theorem t166034_ok : checkTreeNode 12 85 13 [1,8,11,10,7,5,0,3,0,2,4] [] [] t166034 = true := by
  dsimp only [t166034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190955_ok,t190956_ok,t190957_ok]
  decide +kernel
def t166033 : CertTree := (.branch false t190952 [(4,t190953),(8,t190954)])
theorem t166033_ok : checkTreeNode 12 85 13 [1,10,8,7,0,5,9,3,0,2,4] [] [] t166033 = true := by
  dsimp only [t166033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190952_ok,t190953_ok,t190954_ok]
  decide +kernel
def t166032 : CertTree := (.conflictDup 0 3 8 11)
theorem t166032_ok : checkTreeNode 12 85 13 [1,9,8,7,0,5,11,3,12,2,4] [] [] t166032 = true := by
  decide +kernel
def t166031 : CertTree := (.conflictDup 3 5 5 8)
theorem t166031_ok : checkTreeNode 12 85 13 [1,9,8,7,12,5,11,3,0,2,4] [] [] t166031 = true := by
  decide +kernel
def t166030 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166030_ok : checkTreeNode 12 85 13 [1,9,8,7,0,5,11,3,0,2,4] [12] [] t166030 = true := by
  decide +kernel
def t166029 : CertTree := (.conflictDup 6 8 8 10)
theorem t166029_ok : checkTreeNode 12 85 13 [1,8,0,7,10,5,11,3,12,2,4] [] [] t166029 = true := by
  decide +kernel
def t166028 : CertTree := (.conflictDup 2 4 5 8)
theorem t166028_ok : checkTreeNode 12 85 13 [1,8,12,7,10,5,11,3,0,2,4] [] [] t166028 = true := by
  decide +kernel
def t166027 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166027_ok : checkTreeNode 12 85 13 [1,8,0,7,10,5,11,3,0,2,4] [12] [] t166027 = true := by
  decide +kernel
def t166026 : CertTree := (.conflictDup 2 4 8 11)
theorem t166026_ok : checkTreeNode 12 85 13 [1,8,11,7,10,5,0,3,12,2,4] [] [] t166026 = true := by
  decide +kernel
def t166025 : CertTree := (.conflictDup 4 6 6 8)
theorem t166025_ok : checkTreeNode 12 85 13 [1,8,11,7,10,5,12,3,0,2,4] [] [] t166025 = true := by
  decide +kernel
def t166024 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166024_ok : checkTreeNode 12 85 13 [1,8,11,7,10,5,0,3,0,2,4] [12] [] t166024 = true := by
  decide +kernel
def t166023 : CertTree := (.branch false t190949 [(2,t190950),(8,t190951)])
theorem t166023_ok : checkTreeNode 12 85 13 [1,7,0,11,10,5,9,3,0,2,4] [] [] t166023 = true := by
  dsimp only [t166023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190949_ok,t190950_ok,t190951_ok]
  decide +kernel
def t166022 : CertTree := (.branch false t190946 [(3,t190947),(8,t190948)])
theorem t166022_ok : checkTreeNode 12 85 13 [1,7,11,0,10,5,9,3,0,2,4] [] [] t166022 = true := by
  dsimp only [t166022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190946_ok,t190947_ok,t190948_ok]
  decide +kernel
def t166021 : CertTree := (.branch false t190943 [(2,t190944),(8,t190945)])
theorem t166021_ok : checkTreeNode 12 85 13 [1,7,0,10,11,5,9,3,0,2,4] [] [] t166021 = true := by
  dsimp only [t166021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190943_ok,t190944_ok,t190945_ok]
  decide +kernel
def t166020 : CertTree := (.branch false t190940 [(4,t190941),(8,t190942)])
theorem t166020_ok : checkTreeNode 12 85 13 [1,7,11,10,0,5,9,3,0,2,4] [] [] t166020 = true := by
  dsimp only [t166020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190940_ok,t190941_ok,t190942_ok]
  decide +kernel
def t166019 : CertTree := (.conflictDup 5 8 8 11)
theorem t166019_ok : checkTreeNode 12 85 13 [1,7,0,11,9,5,10,3,12,2,4] [] [] t166019 = true := by
  decide +kernel
def t166018 : CertTree := (.conflictDup 0 3 3 5)
theorem t166018_ok : checkTreeNode 12 85 13 [1,7,12,11,9,5,10,3,0,2,4] [] [] t166018 = true := by
  decide +kernel
def t166017 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166017_ok : checkTreeNode 12 85 13 [1,7,0,11,9,5,10,3,0,2,4] [12] [] t166017 = true := by
  decide +kernel
def t166016 : CertTree := (.conflictDup 0 3 8 11)
theorem t166016_ok : checkTreeNode 12 85 13 [1,7,10,11,9,5,0,3,12,2,4] [] [] t166016 = true := by
  decide +kernel
def t166015 : CertTree := (.conflictDup 3 5 5 8)
theorem t166015_ok : checkTreeNode 12 85 13 [1,7,10,11,9,5,12,3,0,2,4] [] [] t166015 = true := by
  decide +kernel
def t166014 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166014_ok : checkTreeNode 12 85 13 [1,7,10,11,9,5,0,3,0,2,4] [12] [] t166014 = true := by
  decide +kernel
def t166013 : CertTree := (.conflictDup 5 8 8 11)
theorem t166013_ok : checkTreeNode 12 85 13 [1,7,0,9,11,5,10,3,12,2,4] [] [] t166013 = true := by
  decide +kernel
def t166012 : CertTree := (.conflictDup 0 4 4 8)
theorem t166012_ok : checkTreeNode 12 85 13 [1,7,12,9,11,5,10,3,0,2,4] [] [] t166012 = true := by
  decide +kernel
def t166011 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166011_ok : checkTreeNode 12 85 13 [1,7,0,9,11,5,10,3,0,2,4] [12] [] t166011 = true := by
  decide +kernel
def t166010 : CertTree := (.conflictDup 0 3 8 11)
theorem t166010_ok : checkTreeNode 12 85 13 [1,7,10,9,11,5,0,3,12,2,4] [] [] t166010 = true := by
  decide +kernel
def t166009 : CertTree := (.conflictDup 3 5 5 8)
theorem t166009_ok : checkTreeNode 12 85 13 [1,7,10,9,11,5,12,3,0,2,4] [] [] t166009 = true := by
  decide +kernel
def t166008 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166008_ok : checkTreeNode 12 85 13 [1,7,10,9,11,5,0,3,0,2,4] [12] [] t166008 = true := by
  decide +kernel
def t166007 : CertTree := (.conflictDup 5 8 8 11)
theorem t166007_ok : checkTreeNode 12 85 13 [1,7,9,11,0,5,10,3,12,2,4] [] [] t166007 = true := by
  decide +kernel
def t166006 : CertTree := (.conflictDup 1 4 4 7)
theorem t166006_ok : checkTreeNode 12 85 13 [1,7,9,11,12,5,10,3,0,2,4] [] [] t166006 = true := by
  decide +kernel
def t166005 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166005_ok : checkTreeNode 12 85 13 [1,7,9,11,0,5,10,3,0,2,4] [12] [] t166005 = true := by
  decide +kernel
def t166004 : CertTree := (.conflictDup 3 5 7 11)
theorem t166004_ok : checkTreeNode 12 85 13 [1,7,9,11,10,5,0,3,12,2,4] [] [] t166004 = true := by
  decide +kernel
def t166003 : CertTree := (.conflictDup 4 6 6 8)
theorem t166003_ok : checkTreeNode 12 85 13 [1,7,9,11,10,5,12,3,0,2,4] [] [] t166003 = true := by
  decide +kernel
def t166002 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166002_ok : checkTreeNode 12 85 13 [1,7,9,11,10,5,0,3,0,2,4] [12] [] t166002 = true := by
  decide +kernel
def t129898 : CertTree := (.conflictDup 3 6 7 11)
theorem t129898_ok : checkTreeNode 12 85 12 [1,9,0,8,7,5,0,3,11,2,4] [] [] t129898 = true := by
  decide +kernel
def t129897 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t129897_ok : checkTreeNode 12 85 12 [1,9,0,8,7,5,11,3,0,2,4] [] [] t129897 = true := by
  decide +kernel
def t129896 : CertTree := (.conflictDup 1 3 3 6)
theorem t129896_ok : checkTreeNode 12 85 12 [1,9,11,8,7,5,0,3,0,2,4] [] [] t129896 = true := by
  decide +kernel
def t129895 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129895_ok : checkTreeNode 12 85 12 [1,9,0,8,7,5,0,3,0,2,4] [11] [] t129895 = true := by
  decide +kernel
def t129894 : CertTree := (.conflictDup 1 3 8 11)
theorem t129894_ok : checkTreeNode 12 85 12 [1,9,8,0,7,5,0,3,11,2,4] [] [] t129894 = true := by
  decide +kernel
def t129893 : CertTree := (.advance 4 6 t166036)
theorem t129893_ok : checkTreeNode 12 85 12 [1,9,8,0,7,5,11,3,0,2,4] [] [] t129893 = true := by
  dsimp only [t129893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166036_ok]
  decide +kernel
def t129892 : CertTree := (.conflictDup 0 3 3 5)
theorem t129892_ok : checkTreeNode 12 85 12 [1,9,8,11,7,5,0,3,0,2,4] [] [] t129892 = true := by
  decide +kernel
def t129891 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129891_ok : checkTreeNode 12 85 12 [1,9,8,0,7,5,0,3,0,2,4] [11] [] t129891 = true := by
  decide +kernel
def t129890 : CertTree := (.conflictDup 6 8 8 10)
theorem t129890_ok : checkTreeNode 12 85 12 [1,8,0,0,7,5,10,3,11,2,4] [] [] t129890 = true := by
  decide +kernel
def t129889 : CertTree := (.conflictDup 3 5 5 8)
theorem t129889_ok : checkTreeNode 12 85 12 [1,8,0,11,7,5,10,3,0,2,4] [] [] t129889 = true := by
  decide +kernel
def t129888 : CertTree := (.advance 4 6 t166035)
theorem t129888_ok : checkTreeNode 12 85 12 [1,8,11,0,7,5,10,3,0,2,4] [] [] t129888 = true := by
  dsimp only [t129888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166035_ok]
  decide +kernel
def t129887 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129887_ok : checkTreeNode 12 85 12 [1,8,0,0,7,5,10,3,0,2,4] [11] [] t129887 = true := by
  decide +kernel
def t129886 : CertTree := (.conflictDup 3 5 8 11)
theorem t129886_ok : checkTreeNode 12 85 12 [1,8,0,10,7,5,0,3,11,2,4] [] [] t129886 = true := by
  decide +kernel
def t129885 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t129885_ok : checkTreeNode 12 85 12 [1,8,0,10,7,5,11,3,0,2,4] [] [] t129885 = true := by
  decide +kernel
def t129884 : CertTree := (.advance 4 6 t166034)
theorem t129884_ok : checkTreeNode 12 85 12 [1,8,11,10,7,5,0,3,0,2,4] [] [] t129884 = true := by
  dsimp only [t129884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166034_ok]
  decide +kernel
def t129883 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129883_ok : checkTreeNode 12 85 12 [1,8,0,10,7,5,0,3,0,2,4] [11] [] t129883 = true := by
  decide +kernel
def t129882 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t129882_ok : checkTreeNode 12 85 12 [1,8,10,0,7,5,0,3,11,2,4] [] [] t129882 = true := by
  decide +kernel
def t129881 : CertTree := (.conflictDup 0 3 5 8)
theorem t129881_ok : checkTreeNode 12 85 12 [1,8,10,0,7,5,11,3,0,2,4] [] [] t129881 = true := by
  decide +kernel
def t129880 : CertTree := (.conflictDup 1 3 3 5)
theorem t129880_ok : checkTreeNode 12 85 12 [1,8,10,11,7,5,0,3,0,2,4] [] [] t129880 = true := by
  decide +kernel
def t129879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129879_ok : checkTreeNode 12 85 12 [1,8,10,0,7,5,0,3,0,2,4] [11] [] t129879 = true := by
  decide +kernel
def t129878 : CertTree := (.conflictDup 4 6 8 10)
theorem t129878_ok : checkTreeNode 12 85 12 [1,9,0,7,8,5,0,3,11,2,4] [] [] t129878 = true := by
  decide +kernel
def t129877 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t129877_ok : checkTreeNode 12 85 12 [1,9,0,7,8,5,11,3,0,2,4] [] [] t129877 = true := by
  decide +kernel
def t129876 : CertTree := (.conflictDup 1 3 3 6)
theorem t129876_ok : checkTreeNode 12 85 12 [1,9,11,7,8,5,0,3,0,2,4] [] [] t129876 = true := by
  decide +kernel
def t129875 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129875_ok : checkTreeNode 12 85 12 [1,9,0,7,8,5,0,3,0,2,4] [11] [] t129875 = true := by
  decide +kernel
def t129874 : CertTree := (.advance 6 8 t166033)
theorem t129874_ok : checkTreeNode 12 85 12 [1,10,8,7,0,5,9,3,0,2,4] [] [] t129874 = true := by
  dsimp only [t129874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166033_ok]
  decide +kernel
def t129873 : CertTree := (.conflictDup 1 3 8 11)
theorem t129873_ok : checkTreeNode 12 85 12 [1,9,8,7,0,5,0,3,11,2,4] [] [] t129873 = true := by
  decide +kernel
def t129872 : CertTree := (.branch false t166030 [(4,t166031),(8,t166032)])
theorem t129872_ok : checkTreeNode 12 85 12 [1,9,8,7,0,5,11,3,0,2,4] [] [] t129872 = true := by
  dsimp only [t129872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166030_ok,t166031_ok,t166032_ok]
  decide +kernel
def t129871 : CertTree := (.conflictDup 0 3 3 5)
theorem t129871_ok : checkTreeNode 12 85 12 [1,9,8,7,11,5,0,3,0,2,4] [] [] t129871 = true := by
  decide +kernel
def t129870 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129870_ok : checkTreeNode 12 85 12 [1,9,8,7,0,5,0,3,0,2,4] [11] [] t129870 = true := by
  decide +kernel
def t129869 : CertTree := (.conflictDup 6 8 8 10)
theorem t129869_ok : checkTreeNode 12 85 12 [1,8,0,7,0,5,10,3,11,2,4] [] [] t129869 = true := by
  decide +kernel
def t129868 : CertTree := (.conflictDup 3 5 5 8)
theorem t129868_ok : checkTreeNode 12 85 12 [1,8,0,7,11,5,10,3,0,2,4] [] [] t129868 = true := by
  decide +kernel
def t129867 : CertTree := (.conflictDup 2 4 5 8)
theorem t129867_ok : checkTreeNode 12 85 12 [1,8,11,7,0,5,10,3,0,2,4] [] [] t129867 = true := by
  decide +kernel
def t129866 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129866_ok : checkTreeNode 12 85 12 [1,8,0,7,0,5,10,3,0,2,4] [11] [] t129866 = true := by
  decide +kernel
def t129865 : CertTree := (.conflictDup 3 5 8 11)
theorem t129865_ok : checkTreeNode 12 85 12 [1,8,0,7,10,5,0,3,11,2,4] [] [] t129865 = true := by
  decide +kernel
def t129864 : CertTree := (.branch false t166027 [(2,t166028),(8,t166029)])
theorem t129864_ok : checkTreeNode 12 85 12 [1,8,0,7,10,5,11,3,0,2,4] [] [] t129864 = true := by
  dsimp only [t129864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166027_ok,t166028_ok,t166029_ok]
  decide +kernel
def t129863 : CertTree := (.branch false t166024 [(6,t166025),(8,t166026)])
theorem t129863_ok : checkTreeNode 12 85 12 [1,8,11,7,10,5,0,3,0,2,4] [] [] t129863 = true := by
  dsimp only [t129863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166024_ok,t166025_ok,t166026_ok]
  decide +kernel
def t129862 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129862_ok : checkTreeNode 12 85 12 [1,8,0,7,10,5,0,3,0,2,4] [11] [] t129862 = true := by
  decide +kernel
def t129861 : CertTree := (.conflictDup 2 4 8 11)
theorem t129861_ok : checkTreeNode 12 85 12 [1,8,10,7,0,5,0,3,11,2,4] [] [] t129861 = true := by
  decide +kernel
def t129860 : CertTree := (.conflictDup 0 3 5 8)
theorem t129860_ok : checkTreeNode 12 85 12 [1,8,10,7,0,5,11,3,0,2,4] [] [] t129860 = true := by
  decide +kernel
def t129859 : CertTree := (.conflictDup 1 3 3 5)
theorem t129859_ok : checkTreeNode 12 85 12 [1,8,10,7,11,5,0,3,0,2,4] [] [] t129859 = true := by
  decide +kernel
def t129858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129858_ok : checkTreeNode 12 85 12 [1,8,10,7,0,5,0,3,0,2,4] [11] [] t129858 = true := by
  decide +kernel
def t129857 : CertTree := (.conflictDup 0 3 8 11)
theorem t129857_ok : checkTreeNode 12 85 12 [1,9,7,0,8,5,0,3,11,2,4] [] [] t129857 = true := by
  decide +kernel
def t129856 : CertTree := (.conflictDup 1 3 5 7)
theorem t129856_ok : checkTreeNode 12 85 12 [1,9,7,0,8,5,11,3,0,2,4] [] [] t129856 = true := by
  decide +kernel
def t129855 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t129855_ok : checkTreeNode 12 85 12 [1,9,7,11,8,5,0,3,0,2,4] [] [] t129855 = true := by
  decide +kernel
def t129854 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129854_ok : checkTreeNode 12 85 12 [1,9,7,0,8,5,0,3,0,2,4] [11] [] t129854 = true := by
  decide +kernel
def t129853 : CertTree := (.conflictDup 0 3 8 11)
theorem t129853_ok : checkTreeNode 12 85 12 [1,9,7,8,0,5,0,3,11,2,4] [] [] t129853 = true := by
  decide +kernel
def t129852 : CertTree := (.conflictDup 1 3 5 7)
theorem t129852_ok : checkTreeNode 12 85 12 [1,9,7,8,0,5,11,3,0,2,4] [] [] t129852 = true := by
  decide +kernel
def t129851 : CertTree := (.conflictDup 1 3 4 6)
theorem t129851_ok : checkTreeNode 12 85 12 [1,9,7,8,11,5,0,3,0,2,4] [] [] t129851 = true := by
  decide +kernel
def t129850 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129850_ok : checkTreeNode 12 85 12 [1,9,7,8,0,5,0,3,0,2,4] [11] [] t129850 = true := by
  decide +kernel
def t129849 : CertTree := (.conflictDup 2 4 8 11)
theorem t129849_ok : checkTreeNode 12 85 12 [1,8,7,10,0,5,0,3,11,2,4] [] [] t129849 = true := by
  decide +kernel
def t129848 : CertTree := (.conflictDup 0 3 5 7)
theorem t129848_ok : checkTreeNode 12 85 12 [1,8,7,10,0,5,11,3,0,2,4] [] [] t129848 = true := by
  decide +kernel
def t129847 : CertTree := (.conflictDup 0 3 4 6)
theorem t129847_ok : checkTreeNode 12 85 12 [1,8,7,10,11,5,0,3,0,2,4] [] [] t129847 = true := by
  decide +kernel
def t129846 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129846_ok : checkTreeNode 12 85 12 [1,8,7,10,0,5,0,3,0,2,4] [11] [] t129846 = true := by
  decide +kernel
def t129845 : CertTree := (.conflictDup 5 8 8 11)
theorem t129845_ok : checkTreeNode 12 85 12 [1,7,0,0,10,5,9,3,11,2,4] [] [] t129845 = true := by
  decide +kernel
def t129844 : CertTree := (.advance 6 8 t166023)
theorem t129844_ok : checkTreeNode 12 85 12 [1,7,0,11,10,5,9,3,0,2,4] [] [] t129844 = true := by
  dsimp only [t129844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166023_ok]
  decide +kernel
def t129843 : CertTree := (.advance 6 8 t166022)
theorem t129843_ok : checkTreeNode 12 85 12 [1,7,11,0,10,5,9,3,0,2,4] [] [] t129843 = true := by
  dsimp only [t129843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166022_ok]
  decide +kernel
def t129842 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129842_ok : checkTreeNode 12 85 12 [1,7,0,0,10,5,9,3,0,2,4] [11] [] t129842 = true := by
  decide +kernel
def t129841 : CertTree := (.conflictDup 5 8 8 11)
theorem t129841_ok : checkTreeNode 12 85 12 [1,7,0,10,0,5,9,3,11,2,4] [] [] t129841 = true := by
  decide +kernel
def t129840 : CertTree := (.advance 6 8 t166021)
theorem t129840_ok : checkTreeNode 12 85 12 [1,7,0,10,11,5,9,3,0,2,4] [] [] t129840 = true := by
  dsimp only [t129840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166021_ok]
  decide +kernel
def t129839 : CertTree := (.advance 6 8 t166020)
theorem t129839_ok : checkTreeNode 12 85 12 [1,7,11,10,0,5,9,3,0,2,4] [] [] t129839 = true := by
  dsimp only [t129839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166020_ok]
  decide +kernel
def t129838 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129838_ok : checkTreeNode 12 85 12 [1,7,0,10,0,5,9,3,0,2,4] [11] [] t129838 = true := by
  decide +kernel
def t129837 : CertTree := (.conflictDup 6 8 8 10)
theorem t129837_ok : checkTreeNode 12 85 12 [1,7,0,0,9,5,10,3,11,2,4] [] [] t129837 = true := by
  decide +kernel
def t129836 : CertTree := (.branch false t166017 [(2,t166018),(8,t166019)])
theorem t129836_ok : checkTreeNode 12 85 12 [1,7,0,11,9,5,10,3,0,2,4] [] [] t129836 = true := by
  dsimp only [t129836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166017_ok,t166018_ok,t166019_ok]
  decide +kernel
def t129835 : CertTree := (.conflictDup 1 3 5 8)
theorem t129835_ok : checkTreeNode 12 85 12 [1,7,11,0,9,5,10,3,0,2,4] [] [] t129835 = true := by
  decide +kernel
def t129834 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129834_ok : checkTreeNode 12 85 12 [1,7,0,0,9,5,10,3,0,2,4] [11] [] t129834 = true := by
  decide +kernel
def t129833 : CertTree := (.conflictDup 4 6 7 9)
theorem t129833_ok : checkTreeNode 12 85 12 [1,7,0,10,9,5,0,3,11,2,4] [] [] t129833 = true := by
  decide +kernel
def t129832 : CertTree := (.conflictDup 4 6 6 8)
theorem t129832_ok : checkTreeNode 12 85 12 [1,7,0,10,9,5,11,3,0,2,4] [] [] t129832 = true := by
  decide +kernel
def t129831 : CertTree := (.conflictDup 0 3 3 5)
theorem t129831_ok : checkTreeNode 12 85 12 [1,7,11,10,9,5,0,3,0,2,4] [] [] t129831 = true := by
  decide +kernel
def t129830 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129830_ok : checkTreeNode 12 85 12 [1,7,0,10,9,5,0,3,0,2,4] [11] [] t129830 = true := by
  decide +kernel
def t129829 : CertTree := (.conflictDup 1 3 8 11)
theorem t129829_ok : checkTreeNode 12 85 12 [1,7,10,0,9,5,0,3,11,2,4] [] [] t129829 = true := by
  decide +kernel
def t129828 : CertTree := (.conflictDup 4 6 6 8)
theorem t129828_ok : checkTreeNode 12 85 12 [1,7,10,0,9,5,11,3,0,2,4] [] [] t129828 = true := by
  decide +kernel
def t129827 : CertTree := (.branch false t166014 [(6,t166015),(8,t166016)])
theorem t129827_ok : checkTreeNode 12 85 12 [1,7,10,11,9,5,0,3,0,2,4] [] [] t129827 = true := by
  dsimp only [t129827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166014_ok,t166015_ok,t166016_ok]
  decide +kernel
def t129826 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129826_ok : checkTreeNode 12 85 12 [1,7,10,0,9,5,0,3,0,2,4] [11] [] t129826 = true := by
  decide +kernel
def t129825 : CertTree := (.conflictDup 6 8 8 10)
theorem t129825_ok : checkTreeNode 12 85 12 [1,7,0,9,0,5,10,3,11,2,4] [] [] t129825 = true := by
  decide +kernel
def t129824 : CertTree := (.branch false t166011 [(2,t166012),(8,t166013)])
theorem t129824_ok : checkTreeNode 12 85 12 [1,7,0,9,11,5,10,3,0,2,4] [] [] t129824 = true := by
  dsimp only [t129824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166011_ok,t166012_ok,t166013_ok]
  decide +kernel
def t129823 : CertTree := (.conflictDup 1 3 5 8)
theorem t129823_ok : checkTreeNode 12 85 12 [1,7,11,9,0,5,10,3,0,2,4] [] [] t129823 = true := by
  decide +kernel
def t129822 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129822_ok : checkTreeNode 12 85 12 [1,7,0,9,0,5,10,3,0,2,4] [11] [] t129822 = true := by
  decide +kernel
def t129821 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t129821_ok : checkTreeNode 12 85 12 [1,7,0,9,10,5,0,3,11,2,4] [] [] t129821 = true := by
  decide +kernel
def t129820 : CertTree := (.conflictDup 3 5 5 8)
theorem t129820_ok : checkTreeNode 12 85 12 [1,7,0,9,10,5,11,3,0,2,4] [] [] t129820 = true := by
  decide +kernel
def t129819 : CertTree := (.conflictDup 0 3 3 5)
theorem t129819_ok : checkTreeNode 12 85 12 [1,7,11,9,10,5,0,3,0,2,4] [] [] t129819 = true := by
  decide +kernel
def t129818 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129818_ok : checkTreeNode 12 85 12 [1,7,0,9,10,5,0,3,0,2,4] [11] [] t129818 = true := by
  decide +kernel
def t129817 : CertTree := (.conflictDup 1 3 8 11)
theorem t129817_ok : checkTreeNode 12 85 12 [1,7,10,9,0,5,0,3,11,2,4] [] [] t129817 = true := by
  decide +kernel
def t129816 : CertTree := (.conflictDup 2 4 5 8)
theorem t129816_ok : checkTreeNode 12 85 12 [1,7,10,9,0,5,11,3,0,2,4] [] [] t129816 = true := by
  decide +kernel
def t129815 : CertTree := (.branch false t166008 [(6,t166009),(8,t166010)])
theorem t129815_ok : checkTreeNode 12 85 12 [1,7,10,9,11,5,0,3,0,2,4] [] [] t129815 = true := by
  dsimp only [t129815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166008_ok,t166009_ok,t166010_ok]
  decide +kernel
def t129814 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129814_ok : checkTreeNode 12 85 12 [1,7,10,9,0,5,0,3,0,2,4] [11] [] t129814 = true := by
  decide +kernel
def t129813 : CertTree := (.conflictDup 0 3 8 11)
theorem t129813_ok : checkTreeNode 12 85 12 [1,7,9,0,0,5,10,3,11,2,4] [] [] t129813 = true := by
  decide +kernel
def t129812 : CertTree := (.conflictDup 1 3 4 6)
theorem t129812_ok : checkTreeNode 12 85 12 [1,7,9,0,11,5,10,3,0,2,4] [] [] t129812 = true := by
  decide +kernel
def t129811 : CertTree := (.branch false t166005 [(4,t166006),(8,t166007)])
theorem t129811_ok : checkTreeNode 12 85 12 [1,7,9,11,0,5,10,3,0,2,4] [] [] t129811 = true := by
  dsimp only [t129811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166005_ok,t166006_ok,t166007_ok]
  decide +kernel
def t129810 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t129810_ok : checkTreeNode 12 85 12 [1,7,9,0,0,5,10,3,0,2,4] [11] [] t129810 = true := by
  decide +kernel
def t129809 : CertTree := (.conflictDup 0 3 8 11)
theorem t129809_ok : checkTreeNode 12 85 12 [1,7,9,0,10,5,0,3,11,2,4] [] [] t129809 = true := by
  decide +kernel
def t129808 : CertTree := (.conflictDup 1 3 5 7)
theorem t129808_ok : checkTreeNode 12 85 12 [1,7,9,0,10,5,11,3,0,2,4] [] [] t129808 = true := by
  decide +kernel
def t129807 : CertTree := (.branch false t166002 [(6,t166003),(8,t166004)])
theorem t129807_ok : checkTreeNode 12 85 12 [1,7,9,11,10,5,0,3,0,2,4] [] [] t129807 = true := by
  dsimp only [t129807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166002_ok,t166003_ok,t166004_ok]
  decide +kernel
def t129806 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129806_ok : checkTreeNode 12 85 12 [1,7,9,0,10,5,0,3,0,2,4] [11] [] t129806 = true := by
  decide +kernel
def t129805 : CertTree := (.conflictDup 0 3 8 11)
theorem t129805_ok : checkTreeNode 12 85 12 [1,7,9,10,0,5,0,3,11,2,4] [] [] t129805 = true := by
  decide +kernel
def t129804 : CertTree := (.conflictDup 2 4 5 8)
theorem t129804_ok : checkTreeNode 12 85 12 [1,7,9,10,0,5,11,3,0,2,4] [] [] t129804 = true := by
  decide +kernel
def t129803 : CertTree := (.conflictDup 1 3 4 6)
theorem t129803_ok : checkTreeNode 12 85 12 [1,7,9,10,11,5,0,3,0,2,4] [] [] t129803 = true := by
  decide +kernel
def t129802 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129802_ok : checkTreeNode 12 85 12 [1,7,9,10,0,5,0,3,0,2,4] [11] [] t129802 = true := by
  decide +kernel
def t92190 : CertTree := (.branch false t129895 [(2,t129896),(6,t129897),(8,t129898)])
theorem t92190_ok : checkTreeNode 12 85 11 [1,9,0,8,7,5,0,3,0,2,4] [] [] t92190 = true := by
  dsimp only [t92190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129895_ok,t129896_ok,t129897_ok,t129898_ok]
  decide +kernel
def t92189 : CertTree := (.branch false t129891 [(3,t129892),(6,t129893),(8,t129894)])
theorem t92189_ok : checkTreeNode 12 85 11 [1,9,8,0,7,5,0,3,0,2,4] [] [] t92189 = true := by
  dsimp only [t92189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129891_ok,t129892_ok,t129893_ok,t129894_ok]
  decide +kernel
def t92188 : CertTree := (.conflictDup 4 6 8 10)
theorem t92188_ok : checkTreeNode 12 85 11 [1,8,0,0,7,5,0,3,10,2,4] [] [] t92188 = true := by
  decide +kernel
def t92187 : CertTree := (.branch false t129887 [(2,t129888),(3,t129889),(8,t129890)])
theorem t92187_ok : checkTreeNode 12 85 11 [1,8,0,0,7,5,10,3,0,2,4] [] [] t92187 = true := by
  dsimp only [t92187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129887_ok,t129888_ok,t129889_ok,t129890_ok]
  decide +kernel
def t92186 : CertTree := (.branch false t129883 [(2,t129884),(6,t129885),(8,t129886)])
theorem t92186_ok : checkTreeNode 12 85 11 [1,8,0,10,7,5,0,3,0,2,4] [] [] t92186 = true := by
  dsimp only [t92186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129883_ok,t129884_ok,t129885_ok,t129886_ok]
  decide +kernel
def t92185 : CertTree := (.branch false t129879 [(3,t129880),(6,t129881),(8,t129882)])
theorem t92185_ok : checkTreeNode 12 85 11 [1,8,10,0,7,5,0,3,0,2,4] [] [] t92185 = true := by
  dsimp only [t92185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129879_ok,t129880_ok,t129881_ok,t129882_ok]
  decide +kernel
def t92184 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t92184_ok : checkTreeNode 12 85 11 [1,8,0,0,7,5,0,3,0,2,4] [10] [] t92184 = true := by
  decide +kernel
def t92183 : CertTree := (.branch false t129875 [(2,t129876),(6,t129877),(8,t129878)])
theorem t92183_ok : checkTreeNode 12 85 11 [1,9,0,7,8,5,0,3,0,2,4] [] [] t92183 = true := by
  dsimp only [t92183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129875_ok,t129876_ok,t129877_ok,t129878_ok]
  decide +kernel
def t92182 : CertTree := (.conflictDup 6 8 8 10)
theorem t92182_ok : checkTreeNode 12 85 11 [1,0,8,7,0,5,9,3,10,2,4] [] [] t92182 = true := by
  decide +kernel
def t92181 : CertTree := (.conflictDup 3 5 5 8)
theorem t92181_ok : checkTreeNode 12 85 11 [1,0,8,7,10,5,9,3,0,2,4] [] [] t92181 = true := by
  decide +kernel
def t92180 : CertTree := (.advance 0 2 t129874)
theorem t92180_ok : checkTreeNode 12 85 11 [1,10,8,7,0,5,9,3,0,2,4] [] [] t92180 = true := by
  dsimp only [t92180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129874_ok]
  decide +kernel
def t92179 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92179_ok : checkTreeNode 12 85 11 [1,0,8,7,0,5,9,3,0,2,4] [10] [] t92179 = true := by
  decide +kernel
def t92178 : CertTree := (.branch false t129870 [(4,t129871),(6,t129872),(8,t129873)])
theorem t92178_ok : checkTreeNode 12 85 11 [1,9,8,7,0,5,0,3,0,2,4] [] [] t92178 = true := by
  dsimp only [t92178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129870_ok,t129871_ok,t129872_ok,t129873_ok]
  decide +kernel
def t92177 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t92177_ok : checkTreeNode 12 85 11 [1,8,0,7,0,5,0,3,10,2,4] [] [] t92177 = true := by
  decide +kernel
def t92176 : CertTree := (.branch false t129866 [(2,t129867),(4,t129868),(8,t129869)])
theorem t92176_ok : checkTreeNode 12 85 11 [1,8,0,7,0,5,10,3,0,2,4] [] [] t92176 = true := by
  dsimp only [t92176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129866_ok,t129867_ok,t129868_ok,t129869_ok]
  decide +kernel
def t92175 : CertTree := (.branch false t129862 [(2,t129863),(6,t129864),(8,t129865)])
theorem t92175_ok : checkTreeNode 12 85 11 [1,8,0,7,10,5,0,3,0,2,4] [] [] t92175 = true := by
  dsimp only [t92175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129862_ok,t129863_ok,t129864_ok,t129865_ok]
  decide +kernel
def t92174 : CertTree := (.branch false t129858 [(4,t129859),(6,t129860),(8,t129861)])
theorem t92174_ok : checkTreeNode 12 85 11 [1,8,10,7,0,5,0,3,0,2,4] [] [] t92174 = true := by
  dsimp only [t92174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129858_ok,t129859_ok,t129860_ok,t129861_ok]
  decide +kernel
def t92173 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92173_ok : checkTreeNode 12 85 11 [1,8,0,7,0,5,0,3,0,2,4] [10] [] t92173 = true := by
  decide +kernel
def t92172 : CertTree := (.branch false t129854 [(3,t129855),(6,t129856),(8,t129857)])
theorem t92172_ok : checkTreeNode 12 85 11 [1,9,7,0,8,5,0,3,0,2,4] [] [] t92172 = true := by
  dsimp only [t92172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129854_ok,t129855_ok,t129856_ok,t129857_ok]
  decide +kernel
def t92171 : CertTree := (.conflictDup 6 8 8 10)
theorem t92171_ok : checkTreeNode 12 85 11 [1,0,7,8,0,5,9,3,10,2,4] [] [] t92171 = true := by
  decide +kernel
def t92170 : CertTree := (.conflictDup 2 4 4 6)
theorem t92170_ok : checkTreeNode 12 85 11 [1,0,7,8,10,5,9,3,0,2,4] [] [] t92170 = true := by
  decide +kernel
def t92169 : CertTree := (.conflictDup 1 3 5 8)
theorem t92169_ok : checkTreeNode 12 85 11 [1,10,7,8,0,5,9,3,0,2,4] [] [] t92169 = true := by
  decide +kernel
def t92168 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92168_ok : checkTreeNode 12 85 11 [1,0,7,8,0,5,9,3,0,2,4] [10] [] t92168 = true := by
  decide +kernel
def t92167 : CertTree := (.branch false t129850 [(4,t129851),(6,t129852),(8,t129853)])
theorem t92167_ok : checkTreeNode 12 85 11 [1,9,7,8,0,5,0,3,0,2,4] [] [] t92167 = true := by
  dsimp only [t92167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129850_ok,t129851_ok,t129852_ok,t129853_ok]
  decide +kernel
def t92166 : CertTree := (.conflictDup 0 3 8 11)
theorem t92166_ok : checkTreeNode 12 85 11 [1,8,7,0,0,5,0,3,10,2,4] [] [] t92166 = true := by
  decide +kernel
def t92165 : CertTree := (.conflictDup 1 3 5 7)
theorem t92165_ok : checkTreeNode 12 85 11 [1,8,7,0,0,5,10,3,0,2,4] [] [] t92165 = true := by
  decide +kernel
def t92164 : CertTree := (.conflictDup 1 3 4 6)
theorem t92164_ok : checkTreeNode 12 85 11 [1,8,7,0,10,5,0,3,0,2,4] [] [] t92164 = true := by
  decide +kernel
def t92163 : CertTree := (.branch false t129846 [(4,t129847),(6,t129848),(8,t129849)])
theorem t92163_ok : checkTreeNode 12 85 11 [1,8,7,10,0,5,0,3,0,2,4] [] [] t92163 = true := by
  dsimp only [t92163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129846_ok,t129847_ok,t129848_ok,t129849_ok]
  decide +kernel
def t92162 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92162_ok : checkTreeNode 12 85 11 [1,8,7,0,0,5,0,3,0,2,4] [10] [] t92162 = true := by
  decide +kernel
def t92161 : CertTree := (.conflictDup 6 8 8 10)
theorem t92161_ok : checkTreeNode 12 85 11 [1,7,0,0,0,5,9,3,10,2,4] [] [] t92161 = true := by
  decide +kernel
def t92160 : CertTree := (.branch false t129842 [(2,t129843),(3,t129844),(8,t129845)])
theorem t92160_ok : checkTreeNode 12 85 11 [1,7,0,0,10,5,9,3,0,2,4] [] [] t92160 = true := by
  dsimp only [t92160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129842_ok,t129843_ok,t129844_ok,t129845_ok]
  decide +kernel
def t92159 : CertTree := (.branch false t129838 [(2,t129839),(4,t129840),(8,t129841)])
theorem t92159_ok : checkTreeNode 12 85 11 [1,7,0,10,0,5,9,3,0,2,4] [] [] t92159 = true := by
  dsimp only [t92159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129838_ok,t129839_ok,t129840_ok,t129841_ok]
  decide +kernel
def t92158 : CertTree := (.conflictDup 1 3 5 8)
theorem t92158_ok : checkTreeNode 12 85 11 [1,7,10,0,0,5,9,3,0,2,4] [] [] t92158 = true := by
  decide +kernel
def t92157 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t92157_ok : checkTreeNode 12 85 11 [1,7,0,0,0,5,9,3,0,2,4] [10] [] t92157 = true := by
  decide +kernel
def t92156 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t92156_ok : checkTreeNode 12 85 11 [1,7,0,0,9,5,0,3,10,2,4] [] [] t92156 = true := by
  decide +kernel
def t92155 : CertTree := (.branch false t129834 [(2,t129835),(3,t129836),(8,t129837)])
theorem t92155_ok : checkTreeNode 12 85 11 [1,7,0,0,9,5,10,3,0,2,4] [] [] t92155 = true := by
  dsimp only [t92155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129834_ok,t129835_ok,t129836_ok,t129837_ok]
  decide +kernel
def t92154 : CertTree := (.branch false t129830 [(2,t129831),(6,t129832),(8,t129833)])
theorem t92154_ok : checkTreeNode 12 85 11 [1,7,0,10,9,5,0,3,0,2,4] [] [] t92154 = true := by
  dsimp only [t92154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129830_ok,t129831_ok,t129832_ok,t129833_ok]
  decide +kernel
def t92153 : CertTree := (.branch false t129826 [(3,t129827),(6,t129828),(8,t129829)])
theorem t92153_ok : checkTreeNode 12 85 11 [1,7,10,0,9,5,0,3,0,2,4] [] [] t92153 = true := by
  dsimp only [t92153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129826_ok,t129827_ok,t129828_ok,t129829_ok]
  decide +kernel
def t92152 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t92152_ok : checkTreeNode 12 85 11 [1,7,0,0,9,5,0,3,0,2,4] [10] [] t92152 = true := by
  decide +kernel
def t92151 : CertTree := (.dual 8 [(1,p 0x1320e61a314824418820c2),(1,p 0x2239cc34629020c6)] [])
theorem t92151_ok : checkTreeNode 12 85 11 [1,7,0,9,0,5,0,3,10,2,4] [] [] t92151 = true := by
  decide +kernel
def t92150 : CertTree := (.branch false t129822 [(2,t129823),(4,t129824),(8,t129825)])
theorem t92150_ok : checkTreeNode 12 85 11 [1,7,0,9,0,5,10,3,0,2,4] [] [] t92150 = true := by
  dsimp only [t92150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129822_ok,t129823_ok,t129824_ok,t129825_ok]
  decide +kernel
def t92149 : CertTree := (.branch false t129818 [(2,t129819),(6,t129820),(8,t129821)])
theorem t92149_ok : checkTreeNode 12 85 11 [1,7,0,9,10,5,0,3,0,2,4] [] [] t92149 = true := by
  dsimp only [t92149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129818_ok,t129819_ok,t129820_ok,t129821_ok]
  decide +kernel
def t92148 : CertTree := (.branch false t129814 [(4,t129815),(6,t129816),(8,t129817)])
theorem t92148_ok : checkTreeNode 12 85 11 [1,7,10,9,0,5,0,3,0,2,4] [] [] t92148 = true := by
  dsimp only [t92148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129814_ok,t129815_ok,t129816_ok,t129817_ok]
  decide +kernel
def t92147 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92147_ok : checkTreeNode 12 85 11 [1,7,0,9,0,5,0,3,0,2,4] [10] [] t92147 = true := by
  decide +kernel
def t92146 : CertTree := (.conflictDup 1 3 8 11)
theorem t92146_ok : checkTreeNode 12 85 11 [1,7,9,0,0,5,0,3,10,2,4] [] [] t92146 = true := by
  decide +kernel
def t92145 : CertTree := (.branch false t129810 [(3,t129811),(4,t129812),(8,t129813)])
theorem t92145_ok : checkTreeNode 12 85 11 [1,7,9,0,0,5,10,3,0,2,4] [] [] t92145 = true := by
  dsimp only [t92145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129810_ok,t129811_ok,t129812_ok,t129813_ok]
  decide +kernel
def t92144 : CertTree := (.branch false t129806 [(3,t129807),(6,t129808),(8,t129809)])
theorem t92144_ok : checkTreeNode 12 85 11 [1,7,9,0,10,5,0,3,0,2,4] [] [] t92144 = true := by
  dsimp only [t92144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129806_ok,t129807_ok,t129808_ok,t129809_ok]
  decide +kernel
def t92143 : CertTree := (.branch false t129802 [(4,t129803),(6,t129804),(8,t129805)])
theorem t92143_ok : checkTreeNode 12 85 11 [1,7,9,10,0,5,0,3,0,2,4] [] [] t92143 = true := by
  dsimp only [t92143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129802_ok,t129803_ok,t129804_ok,t129805_ok]
  decide +kernel
def t92142 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t92142_ok : checkTreeNode 12 85 11 [1,7,9,0,0,5,0,3,0,2,4] [10] [] t92142 = true := by
  decide +kernel
def t55698 : CertTree := (.conflictDup 3 5 8 11)
theorem t55698_ok : checkTreeNode 12 85 10 [1,0,0,8,7,5,0,3,9,2,4] [] [] t55698 = true := by
  decide +kernel
def t55697 : CertTree := (.conflictDup 4 6 6 8)
theorem t55697_ok : checkTreeNode 12 85 10 [1,0,0,8,7,5,9,3,0,2,4] [] [] t55697 = true := by
  decide +kernel
def t55696 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55696_ok : checkTreeNode 12 85 10 [1,0,9,8,7,5,0,3,0,2,4] [] [] t55696 = true := by
  decide +kernel
def t55695 : CertTree := (.advance 0 2 t92190)
theorem t55695_ok : checkTreeNode 12 85 10 [1,9,0,8,7,5,0,3,0,2,4] [] [] t55695 = true := by
  dsimp only [t55695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92190_ok]
  decide +kernel
def t55694 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55694_ok : checkTreeNode 12 85 10 [1,0,0,8,7,5,0,3,0,2,4] [9] [] t55694 = true := by
  decide +kernel
def t55693 : CertTree := (.conflictDup 4 6 7 9)
theorem t55693_ok : checkTreeNode 12 85 10 [1,0,8,0,7,5,0,3,9,2,4] [] [] t55693 = true := by
  decide +kernel
def t55692 : CertTree := (.conflictDup 4 6 6 8)
theorem t55692_ok : checkTreeNode 12 85 10 [1,0,8,0,7,5,9,3,0,2,4] [] [] t55692 = true := by
  decide +kernel
def t55691 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55691_ok : checkTreeNode 12 85 10 [1,0,8,9,7,5,0,3,0,2,4] [] [] t55691 = true := by
  decide +kernel
def t55690 : CertTree := (.advance 0 2 t92189)
theorem t55690_ok : checkTreeNode 12 85 10 [1,9,8,0,7,5,0,3,0,2,4] [] [] t55690 = true := by
  dsimp only [t55690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92189_ok]
  decide +kernel
def t55689 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55689_ok : checkTreeNode 12 85 10 [1,0,8,0,7,5,0,3,0,2,4] [9] [] t55689 = true := by
  decide +kernel
def t55688 : CertTree := (.branch false t92184 [(2,t92185),(3,t92186),(6,t92187),(8,t92188)])
theorem t55688_ok : checkTreeNode 12 85 10 [1,8,0,0,7,5,0,3,0,2,4] [] [] t55688 = true := by
  dsimp only [t55688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92184_ok,t92185_ok,t92186_ok,t92187_ok,t92188_ok]
  decide +kernel
def t55687 : CertTree := (.conflictDup 3 5 8 11)
theorem t55687_ok : checkTreeNode 12 85 10 [1,0,0,7,8,5,0,3,9,2,4] [] [] t55687 = true := by
  decide +kernel
def t55686 : CertTree := (.dual 9997 [(476,p 0x172d2816938b49879a3082),(357,p 0x172d2816938b4985922082),(1310,p 0x38a1082)] [])
theorem t55686_ok : checkTreeNode 12 85 10 [1,0,0,7,8,5,9,3,0,2,4] [] [] t55686 = true := by
  decide +kernel
def t55685 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55685_ok : checkTreeNode 12 85 10 [1,0,9,7,8,5,0,3,0,2,4] [] [] t55685 = true := by
  decide +kernel
def t55684 : CertTree := (.advance 0 2 t92183)
theorem t55684_ok : checkTreeNode 12 85 10 [1,9,0,7,8,5,0,3,0,2,4] [] [] t55684 = true := by
  dsimp only [t55684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92183_ok]
  decide +kernel
def t55683 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55683_ok : checkTreeNode 12 85 10 [1,0,0,7,8,5,0,3,0,2,4] [9] [] t55683 = true := by
  decide +kernel
def t55682 : CertTree := (.conflictDup 2 4 8 11)
theorem t55682_ok : checkTreeNode 12 85 10 [1,0,8,7,0,5,0,3,9,2,4] [] [] t55682 = true := by
  decide +kernel
def t55681 : CertTree := (.branch false t92179 [(1,t92180),(4,t92181),(8,t92182)])
theorem t55681_ok : checkTreeNode 12 85 10 [1,0,8,7,0,5,9,3,0,2,4] [] [] t55681 = true := by
  dsimp only [t55681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92179_ok,t92180_ok,t92181_ok,t92182_ok]
  decide +kernel
def t55680 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55680_ok : checkTreeNode 12 85 10 [1,0,8,7,9,5,0,3,0,2,4] [] [] t55680 = true := by
  decide +kernel
def t55679 : CertTree := (.advance 0 2 t92178)
theorem t55679_ok : checkTreeNode 12 85 10 [1,9,8,7,0,5,0,3,0,2,4] [] [] t55679 = true := by
  dsimp only [t55679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92178_ok]
  decide +kernel
def t55678 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55678_ok : checkTreeNode 12 85 10 [1,0,8,7,0,5,0,3,0,2,4] [9] [] t55678 = true := by
  decide +kernel
def t55677 : CertTree := (.branch false t92173 [(2,t92174),(4,t92175),(6,t92176),(8,t92177)])
theorem t55677_ok : checkTreeNode 12 85 10 [1,8,0,7,0,5,0,3,0,2,4] [] [] t55677 = true := by
  dsimp only [t55677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92173_ok,t92174_ok,t92175_ok,t92176_ok,t92177_ok]
  decide +kernel
def t55676 : CertTree := (.conflictDup 6 8 8 10)
theorem t55676_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,8,3,9,2,4] [] [] t55676 = true := by
  decide +kernel
def t55675 : CertTree := (.dual 9999 [(526,p 0x5cb4a05a4e2d2614929120831a3082),(527,p 0xb94940b10830e1882)] [])
theorem t55675_ok : checkTreeNode 12 85 10 [1,0,7,0,9,5,8,3,0,2,4] [] [] t55675 = true := by
  decide +kernel
def t55674 : CertTree := (.conflictDup 2 4 5 8)
theorem t55674_ok : checkTreeNode 12 85 10 [1,0,7,9,0,5,8,3,0,2,4] [] [] t55674 = true := by
  decide +kernel
def t55673 : CertTree := (.conflictDup 1 3 5 8)
theorem t55673_ok : checkTreeNode 12 85 10 [1,9,7,0,0,5,8,3,0,2,4] [] [] t55673 = true := by
  decide +kernel
def t55672 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55672_ok : checkTreeNode 12 85 10 [1,0,7,0,0,5,8,3,0,2,4] [9] [] t55672 = true := by
  decide +kernel
def t55671 : CertTree := (.dual 10001 [(1667,p 0x1120e60e728d10830e1882),(833,p 0x1e39cc18840a1082),(833,p 0x10840a1082)] [])
theorem t55671_ok : checkTreeNode 12 85 10 [1,0,7,0,8,5,0,3,9,2,4] [] [] t55671 = true := by
  decide +kernel
def t55670 : CertTree := (.dual 9999 [(526,p 0x5cb4a05a4e2d2614929120831a3082),(527,p 0xb94940b10830e1882)] [])
theorem t55670_ok : checkTreeNode 12 85 10 [1,0,7,0,8,5,9,3,0,2,4] [] [] t55670 = true := by
  decide +kernel
def t55669 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55669_ok : checkTreeNode 12 85 10 [1,0,7,9,8,5,0,3,0,2,4] [] [] t55669 = true := by
  decide +kernel
def t55668 : CertTree := (.advance 0 2 t92172)
theorem t55668_ok : checkTreeNode 12 85 10 [1,9,7,0,8,5,0,3,0,2,4] [] [] t55668 = true := by
  dsimp only [t55668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92172_ok]
  decide +kernel
def t55667 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55667_ok : checkTreeNode 12 85 10 [1,0,7,0,8,5,0,3,0,2,4] [9] [] t55667 = true := by
  decide +kernel
def t55666 : CertTree := (.conflictDup 2 4 8 11)
theorem t55666_ok : checkTreeNode 12 85 10 [1,0,7,8,0,5,0,3,9,2,4] [] [] t55666 = true := by
  decide +kernel
def t55665 : CertTree := (.branch false t92168 [(1,t92169),(4,t92170),(8,t92171)])
theorem t55665_ok : checkTreeNode 12 85 10 [1,0,7,8,0,5,9,3,0,2,4] [] [] t55665 = true := by
  dsimp only [t55665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92168_ok,t92169_ok,t92170_ok,t92171_ok]
  decide +kernel
def t55664 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55664_ok : checkTreeNode 12 85 10 [1,0,7,8,9,5,0,3,0,2,4] [] [] t55664 = true := by
  decide +kernel
def t55663 : CertTree := (.advance 0 2 t92167)
theorem t55663_ok : checkTreeNode 12 85 10 [1,9,7,8,0,5,0,3,0,2,4] [] [] t55663 = true := by
  dsimp only [t55663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92167_ok]
  decide +kernel
def t55662 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55662_ok : checkTreeNode 12 85 10 [1,0,7,8,0,5,0,3,0,2,4] [9] [] t55662 = true := by
  decide +kernel
def t55661 : CertTree := (.branch false t92162 [(3,t92163),(4,t92164),(6,t92165),(8,t92166)])
theorem t55661_ok : checkTreeNode 12 85 10 [1,8,7,0,0,5,0,3,0,2,4] [] [] t55661 = true := by
  dsimp only [t55661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92162_ok,t92163_ok,t92164_ok,t92165_ok,t92166_ok]
  decide +kernel
def t55660 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t55660_ok : checkTreeNode 12 85 10 [1,7,0,0,0,5,0,3,9,2,4] [] [] t55660 = true := by
  decide +kernel
def t55659 : CertTree := (.branch false t92157 [(2,t92158),(3,t92159),(4,t92160),(8,t92161)])
theorem t55659_ok : checkTreeNode 12 85 10 [1,7,0,0,0,5,9,3,0,2,4] [] [] t55659 = true := by
  dsimp only [t55659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92157_ok,t92158_ok,t92159_ok,t92160_ok,t92161_ok]
  decide +kernel
def t55658 : CertTree := (.branch false t92152 [(2,t92153),(3,t92154),(6,t92155),(8,t92156)])
theorem t55658_ok : checkTreeNode 12 85 10 [1,7,0,0,9,5,0,3,0,2,4] [] [] t55658 = true := by
  dsimp only [t55658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92152_ok,t92153_ok,t92154_ok,t92155_ok,t92156_ok]
  decide +kernel
def t55657 : CertTree := (.branch false t92147 [(2,t92148),(4,t92149),(6,t92150),(8,t92151)])
theorem t55657_ok : checkTreeNode 12 85 10 [1,7,0,9,0,5,0,3,0,2,4] [] [] t55657 = true := by
  dsimp only [t55657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92147_ok,t92148_ok,t92149_ok,t92150_ok,t92151_ok]
  decide +kernel
def t55656 : CertTree := (.branch false t92142 [(3,t92143),(4,t92144),(6,t92145),(8,t92146)])
theorem t55656_ok : checkTreeNode 12 85 10 [1,7,9,0,0,5,0,3,0,2,4] [] [] t55656 = true := by
  dsimp only [t55656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92142_ok,t92143_ok,t92144_ok,t92145_ok,t92146_ok]
  decide +kernel
def t55655 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t55655_ok : checkTreeNode 12 85 10 [1,7,0,0,0,5,0,3,0,2,4] [9] [] t55655 = true := by
  decide +kernel
def t29826 : CertTree := (.dual 48 [(2,p 0x2e49cc20e51e6962882),(1,p 0x2641cc1ce51a5922082),(2,p 0x2241cc1ce51a4922082),(3,p 0x111ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29826_ok : checkTreeNode 12 85 9 [1,0,0,0,7,5,0,3,8,2,4] [] [] t29826 = true := by
  decide +kernel
def t29825 : CertTree := (.dual 10005 [(267,p 0xb96940b49c5a4c2d25226962882),(600,p 0x5cb4a05a4e25261e6962882),(200,p 0x1238a1082),(1133,p 0x38a1082),(200,p 0xa1082)] [])
theorem t29825_ok : checkTreeNode 12 85 9 [1,0,0,0,7,5,8,3,0,2,4] [] [] t29825 = true := by
  decide +kernel
def t29824 : CertTree := (.branch false t55694 [(1,t55695),(2,t55696),(6,t55697),(8,t55698)])
theorem t29824_ok : checkTreeNode 12 85 9 [1,0,0,8,7,5,0,3,0,2,4] [] [] t29824 = true := by
  dsimp only [t29824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55694_ok,t55695_ok,t55696_ok,t55697_ok,t55698_ok]
  decide +kernel
def t29823 : CertTree := (.branch false t55689 [(1,t55690),(3,t55691),(6,t55692),(8,t55693)])
theorem t29823_ok : checkTreeNode 12 85 9 [1,0,8,0,7,5,0,3,0,2,4] [] [] t29823 = true := by
  dsimp only [t29823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55689_ok,t55690_ok,t55691_ok,t55692_ok,t55693_ok]
  decide +kernel
def t29822 : CertTree := (.advance 0 2 t55688)
theorem t29822_ok : checkTreeNode 12 85 9 [1,8,0,0,7,5,0,3,0,2,4] [] [] t29822 = true := by
  dsimp only [t29822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55688_ok]
  decide +kernel
def t29821 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29821_ok : checkTreeNode 12 85 9 [1,0,0,0,7,5,0,3,0,2,4] [8] [] t29821 = true := by
  decide +kernel
def t29820 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29820_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,0,3,8,2,4] [] [] t29820 = true := by
  decide +kernel
def t29819 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29819_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,8,3,0,2,4] [] [] t29819 = true := by
  decide +kernel
def t29818 : CertTree := (.branch false t55683 [(1,t55684),(2,t55685),(6,t55686),(8,t55687)])
theorem t29818_ok : checkTreeNode 12 85 9 [1,0,0,7,8,5,0,3,0,2,4] [] [] t29818 = true := by
  dsimp only [t29818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55683_ok,t55684_ok,t55685_ok,t55686_ok,t55687_ok]
  decide +kernel
def t29817 : CertTree := (.branch false t55678 [(1,t55679),(4,t55680),(6,t55681),(8,t55682)])
theorem t29817_ok : checkTreeNode 12 85 9 [1,0,8,7,0,5,0,3,0,2,4] [] [] t29817 = true := by
  dsimp only [t29817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55678_ok,t55679_ok,t55680_ok,t55681_ok,t55682_ok]
  decide +kernel
def t29816 : CertTree := (.advance 0 2 t55677)
theorem t29816_ok : checkTreeNode 12 85 9 [1,8,0,7,0,5,0,3,0,2,4] [] [] t29816 = true := by
  dsimp only [t29816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55677_ok]
  decide +kernel
def t29815 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29815_ok : checkTreeNode 12 85 9 [1,0,0,7,0,5,0,3,0,2,4] [8] [] t29815 = true := by
  decide +kernel
def t29814 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29814_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,0,3,8,2,4] [] [] t29814 = true := by
  decide +kernel
def t29813 : CertTree := (.branch false t55672 [(1,t55673),(3,t55674),(4,t55675),(8,t55676)])
theorem t29813_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,8,3,0,2,4] [] [] t29813 = true := by
  dsimp only [t29813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55672_ok,t55673_ok,t55674_ok,t55675_ok,t55676_ok]
  decide +kernel
def t29812 : CertTree := (.branch false t55667 [(1,t55668),(3,t55669),(6,t55670),(8,t55671)])
theorem t29812_ok : checkTreeNode 12 85 9 [1,0,7,0,8,5,0,3,0,2,4] [] [] t29812 = true := by
  dsimp only [t29812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55667_ok,t55668_ok,t55669_ok,t55670_ok,t55671_ok]
  decide +kernel
def t29811 : CertTree := (.branch false t55662 [(1,t55663),(4,t55664),(6,t55665),(8,t55666)])
theorem t29811_ok : checkTreeNode 12 85 9 [1,0,7,8,0,5,0,3,0,2,4] [] [] t29811 = true := by
  dsimp only [t29811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55662_ok,t55663_ok,t55664_ok,t55665_ok,t55666_ok]
  decide +kernel
def t29810 : CertTree := (.advance 0 2 t55661)
theorem t29810_ok : checkTreeNode 12 85 9 [1,8,7,0,0,5,0,3,0,2,4] [] [] t29810 = true := by
  dsimp only [t29810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55661_ok]
  decide +kernel
def t29809 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29809_ok : checkTreeNode 12 85 9 [1,0,7,0,0,5,0,3,0,2,4] [8] [] t29809 = true := by
  decide +kernel
def t29808 : CertTree := (.branch false t55655 [(2,t55656),(3,t55657),(4,t55658),(6,t55659),(8,t55660)])
theorem t29808_ok : checkTreeNode 12 85 9 [1,7,0,0,0,5,0,3,0,2,4] [] [] t29808 = true := by
  dsimp only [t29808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55655_ok,t55656_ok,t55657_ok,t55658_ok,t55659_ok,t55660_ok]
  decide +kernel
def t15163 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t15163_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,0,3,7,2,4] [] [] t15163 = true := by
  decide +kernel
def t15162 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(1250,p 0x69238a1082),(1250,p 0x1238a1082)] [])
theorem t15162_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,7,3,0,2,4] [] [] t15162 = true := by
  decide +kernel
def t15161 : CertTree := (.branch false t29821 [(1,t29822),(2,t29823),(3,t29824),(6,t29825),(8,t29826)])
theorem t15161_ok : checkTreeNode 12 85 8 [1,0,0,0,7,5,0,3,0,2,4] [] [] t15161 = true := by
  dsimp only [t15161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29821_ok,t29822_ok,t29823_ok,t29824_ok,t29825_ok,t29826_ok]
  decide +kernel
def t15160 : CertTree := (.branch false t29815 [(1,t29816),(2,t29817),(4,t29818),(6,t29819),(8,t29820)])
theorem t15160_ok : checkTreeNode 12 85 8 [1,0,0,7,0,5,0,3,0,2,4] [] [] t15160 = true := by
  dsimp only [t15160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29815_ok,t29816_ok,t29817_ok,t29818_ok,t29819_ok,t29820_ok]
  decide +kernel
def t15159 : CertTree := (.branch false t29809 [(1,t29810),(3,t29811),(4,t29812),(6,t29813),(8,t29814)])
theorem t15159_ok : checkTreeNode 12 85 8 [1,0,7,0,0,5,0,3,0,2,4] [] [] t15159 = true := by
  dsimp only [t15159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29809_ok,t29810_ok,t29811_ok,t29812_ok,t29813_ok,t29814_ok]
  decide +kernel
def t15158 : CertTree := (.advance 0 2 t29808)
theorem t15158_ok : checkTreeNode 12 85 8 [1,7,0,0,0,5,0,3,0,2,4] [] [] t15158 = true := by
  dsimp only [t15158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29808_ok]
  decide +kernel
def t15157 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t15157_ok : checkTreeNode 12 85 8 [1,0,0,0,0,5,0,3,0,2,4] [7] [] t15157 = true := by
  decide +kernel
def t7144 : CertTree := (.branch false t15157 [(1,t15158),(2,t15159),(3,t15160),(4,t15161),(6,t15162),(8,t15163)])
theorem t7144_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,0,3,0,2,4] [] [] t7144 = true := by
  dsimp only [t7144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15157_ok,t15158_ok,t15159_ok,t15160_ok,t15161_ok,t15162_ok,t15163_ok]
  decide +kernel
def t2831 : CertTree := (.dual 48 [(2,p 0x175d75d344f34518828c2),(1,p 0x175d74d13cd2c418820c2),(2,p 0x175d74513cd24418820c2),(3,p 0x175d144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t2831_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,0,0,0,2] [5] [] t2831 = true := by
  decide +kernel
def t2824 : CertTree := (.dual 48 [(2,p 0xba689e6962882),(1,p 0x9a279a5922082),(2,p 0x8a279a4922082),(3,p 0x89e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t2824_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,3,5,2,4] [] [] t2824 = true := by
  decide +kernel
def t2823 : CertTree := (.dual 9999 [(370,p 0x2e5a502d272289e5962882),(741,p 0x2e5a502d272289a5922082),(926,p 0x1e59238a1082),(185,p 0x59238a1082),(185,p 0x38a1082)] [])
theorem t2823_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,3,0,2,4] [] [] t2823 = true := by
  decide +kernel
def t2822 : CertTree := (.advance 9 11 t7144)
theorem t2822_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,3,0,2,4] [] [] t2822 = true := by
  dsimp only [t2822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7144_ok]
  decide +kernel
end Pure12L85
