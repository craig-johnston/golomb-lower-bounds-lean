import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179102 : CertTree := (.conflictDup 3 6 7 10)
theorem t179102_ok : checkTreeNode 11 72 12 [3,2,0,1,9,11,4,8,7,6] [] [] t179102 = true := by
  decide +kernel
def t179101 : CertTree := (.conflictDup 1 3 8 10)
theorem t179101_ok : checkTreeNode 11 72 12 [3,2,11,1,9,0,4,8,7,6] [] [] t179101 = true := by
  decide +kernel
def t179100 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179100_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,4,8,7,6] [11] [] t179100 = true := by
  decide +kernel
def t179099 : CertTree := (.conflictDup 3 6 7 9)
theorem t179099_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,4,11,7,6] [] [] t179099 = true := by
  decide +kernel
def t179098 : CertTree := (.conflictDup 1 3 8 10)
theorem t179098_ok : checkTreeNode 11 72 12 [3,2,11,1,9,8,4,0,7,6] [] [] t179098 = true := by
  decide +kernel
def t179097 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179097_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,4,0,7,6] [11] [] t179097 = true := by
  decide +kernel
def t145288 : CertTree := (.branch false t179100 [(2,t179101),(5,t179102)])
theorem t145288_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,4,8,7,6] [] [] t145288 = true := by
  dsimp only [t145288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179100_ok,t179101_ok,t179102_ok]
  decide +kernel
def t145287 : CertTree := (.branch false t179097 [(2,t179098),(7,t179099)])
theorem t145287_ok : checkTreeNode 11 72 11 [3,2,0,1,9,8,4,0,7,6] [] [] t145287 = true := by
  dsimp only [t145287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179097_ok,t179098_ok,t179099_ok]
  decide +kernel
def t145286 : CertTree := (.conflictDup 4 7 7 10)
theorem t145286_ok : checkTreeNode 11 72 11 [3,2,0,1,10,4,8,9,7,6] [] [] t145286 = true := by
  decide +kernel
def t145285 : CertTree := (.conflictDup 1 4 8 10)
theorem t145285_ok : checkTreeNode 11 72 11 [3,2,10,1,0,4,8,9,7,6] [] [] t145285 = true := by
  decide +kernel
def t145284 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145284_ok : checkTreeNode 11 72 11 [3,2,0,1,0,4,8,9,7,6] [10] [] t145284 = true := by
  decide +kernel
def t145283 : CertTree := (.conflictDup 4 6 8 10)
theorem t145283_ok : checkTreeNode 11 72 11 [3,2,0,1,10,4,9,7,8,6] [] [] t145283 = true := by
  decide +kernel
def t145282 : CertTree := (.conflictDup 0 3 7 9)
theorem t145282_ok : checkTreeNode 11 72 11 [3,2,10,1,0,4,9,7,8,6] [] [] t145282 = true := by
  decide +kernel
def t145281 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145281_ok : checkTreeNode 11 72 11 [3,2,0,1,0,4,9,7,8,6] [10] [] t145281 = true := by
  decide +kernel
def t106019 : CertTree := (.conflictDup 5 7 8 10)
theorem t106019_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,4,8,7,6] [] [] t106019 = true := by
  decide +kernel
def t106018 : CertTree := (.advance 3 5 t145288)
theorem t106018_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,4,8,7,6] [] [] t106018 = true := by
  dsimp only [t106018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145288_ok]
  decide +kernel
def t106017 : CertTree := (.conflictDup 0 4 7 9)
theorem t106017_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,4,8,7,6] [] [] t106017 = true := by
  decide +kernel
def t106016 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106016_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,4,8,7,6] [9] [] t106016 = true := by
  decide +kernel
def t106015 : CertTree := (.conflictDup 6 8 8 10)
theorem t106015_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,4,9,7,6] [] [] t106015 = true := by
  decide +kernel
def t106014 : CertTree := (.advance 3 5 t145287)
theorem t106014_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,4,0,7,6] [] [] t106014 = true := by
  dsimp only [t106014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145287_ok]
  decide +kernel
def t106013 : CertTree := (.conflictDup 1 4 5 7)
theorem t106013_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,4,0,7,6] [] [] t106013 = true := by
  decide +kernel
def t106012 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106012_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,4,0,7,6] [9] [] t106012 = true := by
  decide +kernel
def t106011 : CertTree := (.conflictDup 5 7 8 10)
theorem t106011_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,9,8,7,6] [] [] t106011 = true := by
  decide +kernel
def t106010 : CertTree := (.conflictDup 4 6 8 10)
theorem t106010_ok : checkTreeNode 11 72 10 [3,2,0,1,9,4,0,8,7,6] [] [] t106010 = true := by
  decide +kernel
def t106009 : CertTree := (.conflictDup 0 4 7 9)
theorem t106009_ok : checkTreeNode 11 72 10 [3,2,9,1,0,4,0,8,7,6] [] [] t106009 = true := by
  decide +kernel
def t106008 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106008_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,0,8,7,6] [9] [] t106008 = true := by
  decide +kernel
def t106007 : CertTree := (.branch false t145284 [(2,t145285),(4,t145286)])
theorem t106007_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,8,9,7,6] [] [] t106007 = true := by
  dsimp only [t106007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145284_ok,t145285_ok,t145286_ok]
  decide +kernel
def t106006 : CertTree := (.conflictDup 4 6 8 10)
theorem t106006_ok : checkTreeNode 11 72 10 [3,2,0,1,9,4,8,0,7,6] [] [] t106006 = true := by
  decide +kernel
def t106005 : CertTree := (.conflictDup 1 4 5 7)
theorem t106005_ok : checkTreeNode 11 72 10 [3,2,9,1,0,4,8,0,7,6] [] [] t106005 = true := by
  decide +kernel
def t106004 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106004_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,8,0,7,6] [9] [] t106004 = true := by
  decide +kernel
def t106003 : CertTree := (.branch false t145281 [(2,t145282),(4,t145283)])
theorem t106003_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,9,7,8,6] [] [] t106003 = true := by
  dsimp only [t106003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145281_ok,t145282_ok,t145283_ok]
  decide +kernel
def t106002 : CertTree := (.conflictDup 3 6 8 10)
theorem t106002_ok : checkTreeNode 11 72 10 [3,2,0,1,9,4,0,7,8,6] [] [] t106002 = true := by
  decide +kernel
def t106001 : CertTree := (.conflictDup 0 3 8 10)
theorem t106001_ok : checkTreeNode 11 72 10 [3,2,9,1,0,4,0,7,8,6] [] [] t106001 = true := by
  decide +kernel
def t106000 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106000_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,0,7,8,6] [9] [] t106000 = true := by
  decide +kernel
def t105999 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105999_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,7,9,8,6] [] [] t105999 = true := by
  decide +kernel
def t105998 : CertTree := (.conflictDup 3 6 8 10)
theorem t105998_ok : checkTreeNode 11 72 10 [3,2,0,1,9,4,7,0,8,6] [] [] t105998 = true := by
  decide +kernel
def t105997 : CertTree := (.conflictDup 0 3 8 10)
theorem t105997_ok : checkTreeNode 11 72 10 [3,2,9,1,0,4,7,0,8,6] [] [] t105997 = true := by
  decide +kernel
def t105996 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105996_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,7,0,8,6] [9] [] t105996 = true := by
  decide +kernel
def t105995 : CertTree := (.conflictDup 5 7 8 10)
theorem t105995_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,9,8,6,7] [] [] t105995 = true := by
  decide +kernel
def t105994 : CertTree := (.conflictDup 4 6 8 10)
theorem t105994_ok : checkTreeNode 11 72 10 [3,2,0,1,9,4,0,8,6,7] [] [] t105994 = true := by
  decide +kernel
def t105993 : CertTree := (.conflictDup 0 3 7 9)
theorem t105993_ok : checkTreeNode 11 72 10 [3,2,9,1,0,4,0,8,6,7] [] [] t105993 = true := by
  decide +kernel
def t105992 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105992_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,0,8,6,7] [9] [] t105992 = true := by
  decide +kernel
def t105991 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105991_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,8,9,6,7] [] [] t105991 = true := by
  decide +kernel
def t105990 : CertTree := (.conflictDup 4 6 8 10)
theorem t105990_ok : checkTreeNode 11 72 10 [3,2,0,1,9,4,8,0,6,7] [] [] t105990 = true := by
  decide +kernel
def t105989 : CertTree := (.conflictDup 1 4 5 7)
theorem t105989_ok : checkTreeNode 11 72 10 [3,2,9,1,0,4,8,0,6,7] [] [] t105989 = true := by
  decide +kernel
def t105988 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t105988_ok : checkTreeNode 11 72 10 [3,2,0,1,0,4,8,0,6,7] [9] [] t105988 = true := by
  decide +kernel
def t66858 : CertTree := (.branch false t106016 [(2,t106017),(4,t106018),(5,t106019)])
theorem t66858_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,4,8,7,6] [] [] t66858 = true := by
  dsimp only [t66858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106016_ok,t106017_ok,t106018_ok,t106019_ok]
  decide +kernel
def t66857 : CertTree := (.branch false t106012 [(2,t106013),(4,t106014),(7,t106015)])
theorem t66857_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,4,0,7,6] [] [] t66857 = true := by
  dsimp only [t66857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106012_ok,t106013_ok,t106014_ok,t106015_ok]
  decide +kernel
def t66856 : CertTree := (.dual 10000 [(741,p 0x2a520e4c831441882c518828c2),(370,p 0x2a520e44731439882c518828c2)] [])
theorem t66856_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,4,0,7,6] [] [] t66856 = true := by
  decide +kernel
def t66855 : CertTree := (.conflictDup 0 3 8 10)
theorem t66855_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,4,0,7,6] [] [] t66855 = true := by
  decide +kernel
def t66854 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66854_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,4,0,7,6] [8] [] t66854 = true := by
  decide +kernel
def t66853 : CertTree := (.branch false t106008 [(2,t106009),(4,t106010),(6,t106011)])
theorem t66853_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,0,8,7,6] [] [] t66853 = true := by
  dsimp only [t66853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106008_ok,t106009_ok,t106010_ok,t106011_ok]
  decide +kernel
def t66852 : CertTree := (.branch false t106004 [(2,t106005),(4,t106006),(7,t106007)])
theorem t66852_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,8,0,7,6] [] [] t66852 = true := by
  dsimp only [t66852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106004_ok,t106005_ok,t106006_ok,t106007_ok]
  decide +kernel
def t66851 : CertTree := (.conflictDup 3 6 8 10)
theorem t66851_ok : checkTreeNode 11 72 9 [3,2,0,1,8,4,0,0,7,6] [] [] t66851 = true := by
  decide +kernel
def t66850 : CertTree := (.conflictDup 0 3 8 10)
theorem t66850_ok : checkTreeNode 11 72 9 [3,2,8,1,0,4,0,0,7,6] [] [] t66850 = true := by
  decide +kernel
def t66849 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66849_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,0,0,7,6] [8] [] t66849 = true := by
  decide +kernel
def t66848 : CertTree := (.branch false t106000 [(2,t106001),(4,t106002),(6,t106003)])
theorem t66848_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,0,7,8,6] [] [] t66848 = true := by
  dsimp only [t66848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106000_ok,t106001_ok,t106002_ok,t106003_ok]
  decide +kernel
def t66847 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t66847_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,8,7,0,6] [] [] t66847 = true := by
  decide +kernel
def t66846 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t66846_ok : checkTreeNode 11 72 9 [3,2,0,1,8,4,0,7,0,6] [] [] t66846 = true := by
  decide +kernel
def t66845 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t66845_ok : checkTreeNode 11 72 9 [3,2,8,1,0,4,0,7,0,6] [] [] t66845 = true := by
  decide +kernel
def t66844 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66844_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,0,7,0,6] [8] [] t66844 = true := by
  decide +kernel
def t66843 : CertTree := (.branch false t105996 [(2,t105997),(4,t105998),(7,t105999)])
theorem t66843_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,7,0,8,6] [] [] t66843 = true := by
  dsimp only [t66843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105996_ok,t105997_ok,t105998_ok,t105999_ok]
  decide +kernel
def t66842 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t66842_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,7,8,0,6] [] [] t66842 = true := by
  decide +kernel
def t66841 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t66841_ok : checkTreeNode 11 72 9 [3,2,0,1,8,4,7,0,0,6] [] [] t66841 = true := by
  decide +kernel
def t66840 : CertTree := (.conflictDup 1 4 5 7)
theorem t66840_ok : checkTreeNode 11 72 9 [3,2,8,1,0,4,7,0,0,6] [] [] t66840 = true := by
  decide +kernel
def t66839 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t66839_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,7,0,0,6] [8] [] t66839 = true := by
  decide +kernel
def t66838 : CertTree := (.branch false t105992 [(2,t105993),(4,t105994),(6,t105995)])
theorem t66838_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,0,8,6,7] [] [] t66838 = true := by
  dsimp only [t66838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105992_ok,t105993_ok,t105994_ok,t105995_ok]
  decide +kernel
def t66837 : CertTree := (.branch false t105988 [(2,t105989),(4,t105990),(7,t105991)])
theorem t66837_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,8,0,6,7] [] [] t66837 = true := by
  dsimp only [t66837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105988_ok,t105989_ok,t105990_ok,t105991_ok]
  decide +kernel
def t66836 : CertTree := (.conflictDup 3 6 8 10)
theorem t66836_ok : checkTreeNode 11 72 9 [3,2,0,1,8,4,0,0,6,7] [] [] t66836 = true := by
  decide +kernel
def t66835 : CertTree := (.conflictDup 0 3 8 10)
theorem t66835_ok : checkTreeNode 11 72 9 [3,2,8,1,0,4,0,0,6,7] [] [] t66835 = true := by
  decide +kernel
def t66834 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66834_ok : checkTreeNode 11 72 9 [3,2,0,1,0,4,0,0,6,7] [8] [] t66834 = true := by
  decide +kernel
def t35457 : CertTree := (.branch false t66854 [(2,t66855),(4,t66856),(5,t66857),(7,t66858)])
theorem t35457_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,4,0,7,6] [] [] t35457 = true := by
  dsimp only [t35457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66854_ok,t66855_ok,t66856_ok,t66857_ok,t66858_ok]
  decide +kernel
def t35456 : CertTree := (.dual 9999 [(667,p 0xa94940a49c99e39482c518820c2),(666,p 0xa94940a49c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t35456_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,4,7,0,6] [] [] t35456 = true := by
  decide +kernel
def t35455 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t35455_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,4,0,0,6] [] [] t35455 = true := by
  decide +kernel
def t35454 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t35454_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,4,0,0,6] [] [] t35454 = true := by
  decide +kernel
def t35453 : CertTree := (.dual 30 [(1,p 0xaaa520e5511ca40c51852882942),(2,p 0x2aa9483913c62902946),(2,p 0x54a42079a2948),(1,p 0x29291a294a)] [])
theorem t35453_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,4,0,0,6] [] [] t35453 = true := by
  decide +kernel
def t35452 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t35452_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,4,0,0,6] [7] [] t35452 = true := by
  decide +kernel
def t35451 : CertTree := (.branch false t66849 [(2,t66850),(4,t66851),(6,t66852),(7,t66853)])
theorem t35451_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,0,0,7,6] [] [] t35451 = true := by
  dsimp only [t35451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66849_ok,t66850_ok,t66851_ok,t66852_ok,t66853_ok]
  decide +kernel
def t35450 : CertTree := (.branch false t66844 [(2,t66845),(4,t66846),(6,t66847),(8,t66848)])
theorem t35450_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,0,7,0,6] [] [] t35450 = true := by
  dsimp only [t35450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66844_ok,t66845_ok,t66846_ok,t66847_ok,t66848_ok]
  decide +kernel
def t35449 : CertTree := (.branch false t66839 [(2,t66840),(4,t66841),(7,t66842),(8,t66843)])
theorem t35449_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,7,0,0,6] [] [] t35449 = true := by
  dsimp only [t35449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66839_ok,t66840_ok,t66841_ok,t66842_ok,t66843_ok]
  decide +kernel
def t35448 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t35448_ok : checkTreeNode 11 72 8 [3,2,0,1,7,4,0,0,0,6] [] [] t35448 = true := by
  decide +kernel
def t35447 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t35447_ok : checkTreeNode 11 72 8 [3,2,7,1,0,4,0,0,0,6] [] [] t35447 = true := by
  decide +kernel
def t35446 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35446_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,0,0,0,6] [7] [] t35446 = true := by
  decide +kernel
def t35445 : CertTree := (.branch false t66834 [(2,t66835),(4,t66836),(6,t66837),(7,t66838)])
theorem t35445_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,0,0,6,7] [] [] t35445 = true := by
  dsimp only [t35445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66834_ok,t66835_ok,t66836_ok,t66837_ok,t66838_ok]
  decide +kernel
def t35444 : CertTree := (.dual 50 [(1,p 0x15294914a41528e622414834618830c2),(1,p 0x15294914a41528e622414834518828c2),(1,p 0x15294914a41524e622414834518828c2),(3,p 0x15294914a41320e61a314824418820c2)] [])
theorem t35444_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,0,7,6,0] [] [] t35444 = true := by
  decide +kernel
def t35443 : CertTree := (.dual 10001 [(417,p 0x1529492a520e25061e394834518828c2),(833,p 0x1529492a520e25061e39482c418820c2)] [])
theorem t35443_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,7,0,6,0] [] [] t35443 = true := by
  decide +kernel
def t35442 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t35442_ok : checkTreeNode 11 72 8 [3,2,0,1,7,4,0,0,6,0] [] [] t35442 = true := by
  decide +kernel
def t35441 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35441_ok : checkTreeNode 11 72 8 [3,2,7,1,0,4,0,0,6,0] [] [] t35441 = true := by
  decide +kernel
def t35440 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35440_ok : checkTreeNode 11 72 8 [3,2,0,1,0,4,0,0,6,0] [7] [] t35440 = true := by
  decide +kernel
def t15961 : CertTree := (.branch false t35452 [(2,t35453),(4,t35454),(5,t35455),(7,t35456),(8,t35457)])
theorem t15961_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,4,0,0,6] [] [] t15961 = true := by
  dsimp only [t15961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35452_ok,t35453_ok,t35454_ok,t35455_ok,t35456_ok,t35457_ok]
  decide +kernel
def t15960 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c99e39482c518820c2),(666,p 0x2a529254a41c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t15960_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,4,0,6,0] [] [] t15960 = true := by
  decide +kernel
def t15959 : CertTree := (.dual 9999 [(667,p 0x2aa94940a49c99e39482c518820c2),(666,p 0x2aa94940a49c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t15959_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,4,6,0,0] [] [] t15959 = true := by
  decide +kernel
def t15958 : CertTree := (.dual 20 [(1,p 0x2aaaa520e25061e39482c418820c2),(1,p 0x2aaaa4a0e21061e39482c418820c2),(1,p 0x2aaaa4a0e21061e394824418820c2),(3,p 0x2a4a52)] [])
theorem t15958_ok : checkTreeNode 11 72 7 [3,2,0,1,0,6,4,0,0,0] [] [] t15958 = true := by
  decide +kernel
def t15957 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e4c731439882c518820c2),(666,p 0x2aaaa520e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t15957_ok : checkTreeNode 11 72 7 [3,2,0,1,6,0,4,0,0,0] [] [] t15957 = true := by
  decide +kernel
def t15956 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t15956_ok : checkTreeNode 11 72 7 [3,2,6,1,0,0,4,0,0,0] [] [] t15956 = true := by
  decide +kernel
def t15955 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t15955_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,4,0,0,0] [6] [] t15955 = true := by
  decide +kernel
def t15954 : CertTree := (.branch false t35446 [(2,t35447),(4,t35448),(6,t35449),(7,t35450),(8,t35451)])
theorem t15954_ok : checkTreeNode 11 72 7 [3,2,0,1,0,4,0,0,0,6] [] [] t15954 = true := by
  dsimp only [t15954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35446_ok,t35447_ok,t35448_ok,t35449_ok,t35450_ok,t35451_ok]
  decide +kernel
def t15953 : CertTree := (.branch false t35440 [(2,t35441),(4,t35442),(6,t35443),(7,t35444),(9,t35445)])
theorem t15953_ok : checkTreeNode 11 72 7 [3,2,0,1,0,4,0,0,6,0] [] [] t15953 = true := by
  dsimp only [t15953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35440_ok,t35441_ok,t35442_ok,t35443_ok,t35444_ok,t35445_ok]
  decide +kernel
def t15952 : CertTree := (.dual 9997 [(588,p 0x2aa94941528e622414834618828c2),(588,p 0x2aa94941320e61a314824418820c2),(2353,p 0x2a4a52)] [])
theorem t15952_ok : checkTreeNode 11 72 7 [3,2,0,1,0,4,0,6,0,0] [] [] t15952 = true := by
  decide +kernel
def t15951 : CertTree := (.dual 20 [(1,p 0x2aaaa520e25061e39482c418820c2),(1,p 0x2aaaa4a0e21061e39482c418820c2),(1,p 0x2aaaa4a0e21061e394824418820c2),(3,p 0x2a4a52)] [])
theorem t15951_ok : checkTreeNode 11 72 7 [3,2,0,1,0,4,6,0,0,0] [] [] t15951 = true := by
  decide +kernel
def t15950 : CertTree := (.dual 10002 [(370,p 0x2aaaaa92730839441c834618830c2),(618,p 0x2aaaaa90730739439c82c518828c2),(308,p 0x2aaa639ce),(679,p 0x2aaa239ce),(62,p 0xaaa4210),(617,p 0xaa64210),(679,p 0x2a4a52)] [])
theorem t15950_ok : checkTreeNode 11 72 7 [3,2,0,1,6,4,0,0,0,0] [] [] t15950 = true := by
  decide +kernel
def t15949 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t15949_ok : checkTreeNode 11 72 7 [3,2,6,1,0,4,0,0,0,0] [] [] t15949 = true := by
  decide +kernel
def t15948 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t15948_ok : checkTreeNode 11 72 7 [3,2,0,1,0,4,0,0,0,0] [6] [] t15948 = true := by
  decide +kernel
def t5485 : CertTree := (.branch false t15955 [(2,t15956),(4,t15957),(5,t15958),(7,t15959),(8,t15960),(9,t15961)])
theorem t5485_ok : checkTreeNode 11 72 6 [3,2,0,1,0,0,4,0,0,0] [] [] t5485 = true := by
  dsimp only [t5485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15955_ok,t15956_ok,t15957_ok,t15958_ok,t15959_ok,t15960_ok,t15961_ok]
  decide +kernel
def t5484 : CertTree := (.branch false t15948 [(2,t15949),(4,t15950),(6,t15951),(7,t15952),(8,t15953),(9,t15954)])
theorem t5484_ok : checkTreeNode 11 72 6 [3,2,0,1,0,4,0,0,0,0] [] [] t5484 = true := by
  dsimp only [t5484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15948_ok,t15949_ok,t15950_ok,t15951_ok,t15952_ok,t15953_ok,t15954_ok]
  decide +kernel
def t1462 : CertTree := (.advance 0 2 t5485)
theorem t1462_ok : checkTreeNode 11 72 5 [3,2,0,1,0,0,4,0,0,0] [] [] t1462 = true := by
  dsimp only [t1462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5485_ok]
  decide +kernel
def t1461 : CertTree := (.advance 0 2 t5484)
theorem t1461_ok : checkTreeNode 11 72 5 [3,2,0,1,0,4,0,0,0,0] [] [] t1461 = true := by
  dsimp only [t1461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5484_ok]
  decide +kernel
end Pure11L72
