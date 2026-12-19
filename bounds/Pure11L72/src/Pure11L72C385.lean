import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225818 : CertTree := (.conflictDup 0 3 7 9)
theorem t225818_ok : checkTreeNode 11 72 16 [1,2,15,5,7,4,9,10,8,6] [] [] t225818 = true := by
  decide +kernel
def t225817 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225817_ok : checkTreeNode 11 72 16 [1,2,0,5,7,4,9,10,8,6] [15] [] t225817 = true := by
  decide +kernel
def t220327 : CertTree := (.branch false t225817 [(2,t225818)])
theorem t220327_ok : checkTreeNode 11 72 15 [1,2,0,5,7,4,9,10,8,6] [] [] t220327 = true := by
  dsimp only [t220327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225817_ok,t225818_ok]
  decide +kernel
def t207679 : CertTree := (.advance 8 10 t220327)
theorem t207679_ok : checkTreeNode 11 72 14 [1,2,0,5,7,4,9,10,8,6] [] [] t207679 = true := by
  dsimp only [t207679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220327_ok]
  decide +kernel
def t207678 : CertTree := (.conflictDup 1 3 8 10)
theorem t207678_ok : checkTreeNode 11 72 14 [1,2,13,5,7,4,10,8,9,6] [] [] t207678 = true := by
  decide +kernel
def t207677 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207677_ok : checkTreeNode 11 72 14 [1,2,0,5,7,4,10,8,9,6] [13] [] t207677 = true := by
  decide +kernel
def t183413 : CertTree := (.advance 5 7 t207679)
theorem t183413_ok : checkTreeNode 11 72 13 [1,2,0,5,7,4,9,10,8,6] [] [] t183413 = true := by
  dsimp only [t183413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207679_ok]
  decide +kernel
def t183412 : CertTree := (.branch false t207677 [(2,t207678)])
theorem t183412_ok : checkTreeNode 11 72 13 [1,2,0,5,7,4,10,8,9,6] [] [] t183412 = true := by
  dsimp only [t183412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207677_ok,t207678_ok]
  decide +kernel
def t150832 : CertTree := (.conflictDup 2 4 8 10)
theorem t150832_ok : checkTreeNode 11 72 12 [1,2,11,5,9,4,8,7,10,6] [] [] t150832 = true := by
  decide +kernel
def t150831 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t150831_ok : checkTreeNode 11 72 12 [1,2,0,5,9,4,8,7,10,6] [11] [] t150831 = true := by
  decide +kernel
def t150830 : CertTree := (.advance 3 5 t183413)
theorem t150830_ok : checkTreeNode 11 72 12 [1,2,0,5,7,4,9,10,8,6] [] [] t150830 = true := by
  dsimp only [t150830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183413_ok]
  decide +kernel
def t150829 : CertTree := (.advance 3 5 t183412)
theorem t150829_ok : checkTreeNode 11 72 12 [1,2,0,5,7,4,10,8,9,6] [] [] t150829 = true := by
  dsimp only [t150829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183412_ok]
  decide +kernel
def t150828 : CertTree := (.conflictDup 4 7 7 9)
theorem t150828_ok : checkTreeNode 11 72 12 [1,2,0,5,9,4,6,11,8,7] [] [] t150828 = true := by
  decide +kernel
def t150827 : CertTree := (.conflictDup 0 4 4 7)
theorem t150827_ok : checkTreeNode 11 72 12 [1,2,11,5,9,4,6,0,8,7] [] [] t150827 = true := by
  decide +kernel
def t150826 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150826_ok : checkTreeNode 11 72 12 [1,2,0,5,9,4,6,0,8,7] [11] [] t150826 = true := by
  decide +kernel
def t150825 : CertTree := (.conflictDup 3 5 8 10)
theorem t150825_ok : checkTreeNode 11 72 12 [1,2,0,5,11,4,6,8,9,7] [] [] t150825 = true := by
  decide +kernel
def t150824 : CertTree := (.conflictDup 2 4 8 10)
theorem t150824_ok : checkTreeNode 11 72 12 [1,2,11,5,0,4,6,8,9,7] [] [] t150824 = true := by
  decide +kernel
def t150823 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150823_ok : checkTreeNode 11 72 12 [1,2,0,5,0,4,6,8,9,7] [11] [] t150823 = true := by
  decide +kernel
def t150822 : CertTree := (.conflictDup 3 6 7 9)
theorem t150822_ok : checkTreeNode 11 72 12 [1,2,0,5,9,4,6,11,7,8] [] [] t150822 = true := by
  decide +kernel
def t150821 : CertTree := (.conflictDup 0 4 4 7)
theorem t150821_ok : checkTreeNode 11 72 12 [1,2,11,5,9,4,6,0,7,8] [] [] t150821 = true := by
  decide +kernel
def t150820 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150820_ok : checkTreeNode 11 72 12 [1,2,0,5,9,4,6,0,7,8] [11] [] t150820 = true := by
  decide +kernel
def t112039 : CertTree := (.conflictDup 4 7 7 10)
theorem t112039_ok : checkTreeNode 11 72 11 [1,2,0,5,10,4,8,9,7,6] [] [] t112039 = true := by
  decide +kernel
def t112038 : CertTree := (.conflictDup 0 3 8 10)
theorem t112038_ok : checkTreeNode 11 72 11 [1,2,10,5,0,4,8,9,7,6] [] [] t112038 = true := by
  decide +kernel
def t112037 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112037_ok : checkTreeNode 11 72 11 [1,2,0,5,0,4,8,9,7,6] [10] [] t112037 = true := by
  decide +kernel
def t112036 : CertTree := (.conflictDup 4 6 8 10)
theorem t112036_ok : checkTreeNode 11 72 11 [1,2,0,5,10,4,9,7,8,6] [] [] t112036 = true := by
  decide +kernel
def t112035 : CertTree := (.conflictDup 2 4 7 9)
theorem t112035_ok : checkTreeNode 11 72 11 [1,2,10,5,0,4,9,7,8,6] [] [] t112035 = true := by
  decide +kernel
def t112034 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112034_ok : checkTreeNode 11 72 11 [1,2,0,5,0,4,9,7,8,6] [10] [] t112034 = true := by
  decide +kernel
def t112033 : CertTree := (.branch false t150831 [(2,t150832)])
theorem t112033_ok : checkTreeNode 11 72 11 [1,2,0,5,9,4,8,7,10,6] [] [] t112033 = true := by
  dsimp only [t112033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150831_ok,t150832_ok]
  decide +kernel
def t112032 : CertTree := (.conflictDup 2 4 6 8)
theorem t112032_ok : checkTreeNode 11 72 11 [1,2,10,5,9,4,8,7,0,6] [] [] t112032 = true := by
  decide +kernel
def t112031 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112031_ok : checkTreeNode 11 72 11 [1,2,0,5,9,4,8,7,0,6] [10] [] t112031 = true := by
  decide +kernel
def t112030 : CertTree := (.conflictDup 4 7 7 10)
theorem t112030_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,10,7,9,6] [] [] t112030 = true := by
  decide +kernel
def t112029 : CertTree := (.conflictDup 2 4 8 10)
theorem t112029_ok : checkTreeNode 11 72 11 [1,2,10,5,8,4,0,7,9,6] [] [] t112029 = true := by
  decide +kernel
def t112028 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112028_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,0,7,9,6] [10] [] t112028 = true := by
  decide +kernel
def t112027 : CertTree := (.conflictDup 4 6 8 10)
theorem t112027_ok : checkTreeNode 11 72 11 [1,2,0,5,10,4,7,9,8,6] [] [] t112027 = true := by
  decide +kernel
def t112026 : CertTree := (.conflictDup 1 4 7 9)
theorem t112026_ok : checkTreeNode 11 72 11 [1,2,10,5,0,4,7,9,8,6] [] [] t112026 = true := by
  decide +kernel
def t112025 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112025_ok : checkTreeNode 11 72 11 [1,2,0,5,0,4,7,9,8,6] [10] [] t112025 = true := by
  decide +kernel
def t112024 : CertTree := (.conflictDup 3 6 7 9)
theorem t112024_ok : checkTreeNode 11 72 11 [1,2,0,5,9,4,7,8,10,6] [] [] t112024 = true := by
  decide +kernel
def t112023 : CertTree := (.conflictDup 2 4 6 8)
theorem t112023_ok : checkTreeNode 11 72 11 [1,2,10,5,9,4,7,8,0,6] [] [] t112023 = true := by
  decide +kernel
def t112022 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112022_ok : checkTreeNode 11 72 11 [1,2,0,5,9,4,7,8,0,6] [10] [] t112022 = true := by
  decide +kernel
def t112021 : CertTree := (.conflictDup 4 7 7 9)
theorem t112021_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,7,10,9,6] [] [] t112021 = true := by
  decide +kernel
def t112020 : CertTree := (.conflictDup 2 4 8 10)
theorem t112020_ok : checkTreeNode 11 72 11 [1,2,10,5,8,4,7,0,9,6] [] [] t112020 = true := by
  decide +kernel
def t112019 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112019_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,7,0,9,6] [10] [] t112019 = true := by
  decide +kernel
def t112018 : CertTree := (.conflictDup 6 8 8 10)
theorem t112018_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,7,9,10,6] [] [] t112018 = true := by
  decide +kernel
def t112017 : CertTree := (.conflictDup 1 3 4 6)
theorem t112017_ok : checkTreeNode 11 72 11 [1,2,10,5,8,4,7,9,0,6] [] [] t112017 = true := by
  decide +kernel
def t112016 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112016_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,7,9,0,6] [10] [] t112016 = true := by
  decide +kernel
def t112015 : CertTree := (.conflictDup 5 7 8 10)
theorem t112015_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,10,9,8,6] [] [] t112015 = true := by
  decide +kernel
def t112014 : CertTree := (.conflictDup 1 4 7 9)
theorem t112014_ok : checkTreeNode 11 72 11 [1,2,10,5,7,4,0,9,8,6] [] [] t112014 = true := by
  decide +kernel
def t112013 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112013_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,0,9,8,6] [10] [] t112013 = true := by
  decide +kernel
def t112012 : CertTree := (.advance 4 6 t150830)
theorem t112012_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,9,10,8,6] [] [] t112012 = true := by
  dsimp only [t112012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150830_ok]
  decide +kernel
def t112011 : CertTree := (.conflictDup 0 3 5 7)
theorem t112011_ok : checkTreeNode 11 72 11 [1,2,10,5,7,4,9,0,8,6] [] [] t112011 = true := by
  decide +kernel
def t112010 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112010_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,9,0,8,6] [10] [] t112010 = true := by
  decide +kernel
def t112009 : CertTree := (.advance 4 6 t150829)
theorem t112009_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,10,8,9,6] [] [] t112009 = true := by
  dsimp only [t112009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150829_ok]
  decide +kernel
def t112008 : CertTree := (.conflictDup 2 4 8 10)
theorem t112008_ok : checkTreeNode 11 72 11 [1,2,10,5,7,4,0,8,9,6] [] [] t112008 = true := by
  decide +kernel
def t112007 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112007_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,0,8,9,6] [10] [] t112007 = true := by
  decide +kernel
def t112006 : CertTree := (.conflictDup 3 6 8 10)
theorem t112006_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,9,8,10,6] [] [] t112006 = true := by
  decide +kernel
def t112005 : CertTree := (.conflictDup 1 4 6 8)
theorem t112005_ok : checkTreeNode 11 72 11 [1,2,10,5,7,4,9,8,0,6] [] [] t112005 = true := by
  decide +kernel
def t112004 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112004_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,9,8,0,6] [10] [] t112004 = true := by
  decide +kernel
def t112003 : CertTree := (.conflictDup 4 7 7 10)
theorem t112003_ok : checkTreeNode 11 72 11 [1,2,0,5,10,4,8,9,6,7] [] [] t112003 = true := by
  decide +kernel
def t112002 : CertTree := (.conflictDup 0 3 8 10)
theorem t112002_ok : checkTreeNode 11 72 11 [1,2,10,5,0,4,8,9,6,7] [] [] t112002 = true := by
  decide +kernel
def t112001 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112001_ok : checkTreeNode 11 72 11 [1,2,0,5,0,4,8,9,6,7] [10] [] t112001 = true := by
  decide +kernel
def t112000 : CertTree := (.conflictDup 4 6 8 10)
theorem t112000_ok : checkTreeNode 11 72 11 [1,2,0,5,10,4,7,9,6,8] [] [] t112000 = true := by
  decide +kernel
def t111999 : CertTree := (.conflictDup 2 4 7 9)
theorem t111999_ok : checkTreeNode 11 72 11 [1,2,10,5,0,4,7,9,6,8] [] [] t111999 = true := by
  decide +kernel
def t111998 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111998_ok : checkTreeNode 11 72 11 [1,2,0,5,0,4,7,9,6,8] [10] [] t111998 = true := by
  decide +kernel
def t111997 : CertTree := (.conflictDup 5 7 8 10)
theorem t111997_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,10,9,6,8] [] [] t111997 = true := by
  decide +kernel
def t111996 : CertTree := (.conflictDup 2 4 7 9)
theorem t111996_ok : checkTreeNode 11 72 11 [1,2,10,5,7,4,0,9,6,8] [] [] t111996 = true := by
  decide +kernel
def t111995 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111995_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,0,9,6,8] [10] [] t111995 = true := by
  decide +kernel
def t111994 : CertTree := (.conflictDup 3 6 7 9)
theorem t111994_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,9,10,6,8] [] [] t111994 = true := by
  decide +kernel
def t111993 : CertTree := (.conflictDup 0 3 5 7)
theorem t111993_ok : checkTreeNode 11 72 11 [1,2,10,5,7,4,9,0,6,8] [] [] t111993 = true := by
  decide +kernel
def t111992 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111992_ok : checkTreeNode 11 72 11 [1,2,0,5,7,4,9,0,6,8] [10] [] t111992 = true := by
  decide +kernel
def t111991 : CertTree := (.conflictDup 4 7 7 10)
theorem t111991_ok : checkTreeNode 11 72 11 [1,2,0,5,10,4,8,6,9,7] [] [] t111991 = true := by
  decide +kernel
def t111990 : CertTree := (.conflictDup 2 4 7 9)
theorem t111990_ok : checkTreeNode 11 72 11 [1,2,10,5,0,4,8,6,9,7] [] [] t111990 = true := by
  decide +kernel
def t111989 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111989_ok : checkTreeNode 11 72 11 [1,2,0,5,0,4,8,6,9,7] [10] [] t111989 = true := by
  decide +kernel
def t111988 : CertTree := (.conflictDup 6 8 8 10)
theorem t111988_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,10,6,9,7] [] [] t111988 = true := by
  decide +kernel
def t111987 : CertTree := (.conflictDup 2 4 7 9)
theorem t111987_ok : checkTreeNode 11 72 11 [1,2,10,5,8,4,0,6,9,7] [] [] t111987 = true := by
  decide +kernel
def t111986 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111986_ok : checkTreeNode 11 72 11 [1,2,0,5,8,4,0,6,9,7] [10] [] t111986 = true := by
  decide +kernel
def t111985 : CertTree := (.branch false t150826 [(2,t150827),(7,t150828)])
theorem t111985_ok : checkTreeNode 11 72 11 [1,2,0,5,9,4,6,0,8,7] [] [] t111985 = true := by
  dsimp only [t111985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150826_ok,t150827_ok,t150828_ok]
  decide +kernel
def t111984 : CertTree := (.branch false t150823 [(2,t150824),(4,t150825)])
theorem t111984_ok : checkTreeNode 11 72 11 [1,2,0,5,0,4,6,8,9,7] [] [] t111984 = true := by
  dsimp only [t111984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150823_ok,t150824_ok,t150825_ok]
  decide +kernel
def t111983 : CertTree := (.branch false t150820 [(2,t150821),(7,t150822)])
theorem t111983_ok : checkTreeNode 11 72 11 [1,2,0,5,9,4,6,0,7,8] [] [] t111983 = true := by
  dsimp only [t111983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150820_ok,t150821_ok,t150822_ok]
  decide +kernel
def t72616 : CertTree := (.conflictDup 5 7 8 10)
theorem t72616_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,9,8,7,6] [] [] t72616 = true := by
  decide +kernel
def t72615 : CertTree := (.conflictDup 4 6 8 10)
theorem t72615_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,0,8,7,6] [] [] t72615 = true := by
  decide +kernel
def t72614 : CertTree := (.dual 10000 [(1667,p 0x1120e61a2948),(1666,p 0xf1ce61a2948)] [])
theorem t72614_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,0,8,7,6] [] [] t72614 = true := by
  decide +kernel
def t72613 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72613_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,0,8,7,6] [9] [] t72613 = true := by
  decide +kernel
def t72612 : CertTree := (.branch false t112037 [(2,t112038),(4,t112039)])
theorem t72612_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,9,7,6] [] [] t72612 = true := by
  dsimp only [t72612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112037_ok,t112038_ok,t112039_ok]
  decide +kernel
def t72611 : CertTree := (.conflictDup 4 6 8 10)
theorem t72611_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,8,0,7,6] [] [] t72611 = true := by
  decide +kernel
def t72610 : CertTree := (.conflictDup 0 3 5 7)
theorem t72610_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,8,0,7,6] [] [] t72610 = true := by
  decide +kernel
def t72609 : CertTree := (.dual 9999 [(833,p 0x2a520e29061e394834618820c2),(278,p 0x2a520e29061e394824418820c2)] [])
theorem t72609_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,0,7,6] [9] [] t72609 = true := by
  decide +kernel
def t72608 : CertTree := (.branch false t112034 [(2,t112035),(4,t112036)])
theorem t72608_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,9,7,8,6] [] [] t72608 = true := by
  dsimp only [t72608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112034_ok,t112035_ok,t112036_ok]
  decide +kernel
def t72607 : CertTree := (.conflictDup 3 5 8 10)
theorem t72607_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,0,7,8,6] [] [] t72607 = true := by
  decide +kernel
def t72606 : CertTree := (.conflictDup 2 4 8 10)
theorem t72606_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,0,7,8,6] [] [] t72606 = true := by
  decide +kernel
def t72605 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72605_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,0,7,8,6] [9] [] t72605 = true := by
  decide +kernel
def t72604 : CertTree := (.conflictDup 6 8 8 10)
theorem t72604_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,7,9,6] [] [] t72604 = true := by
  decide +kernel
def t72603 : CertTree := (.branch false t112031 [(2,t112032),(8,t112033)])
theorem t72603_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,8,7,0,6] [] [] t72603 = true := by
  dsimp only [t72603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112031_ok,t112032_ok,t112033_ok]
  decide +kernel
def t72602 : CertTree := (.conflictDup 0 3 5 7)
theorem t72602_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,8,7,0,6] [] [] t72602 = true := by
  decide +kernel
def t72601 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72601_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,7,0,6] [9] [] t72601 = true := by
  decide +kernel
def t72600 : CertTree := (.branch false t112028 [(2,t112029),(6,t112030)])
theorem t72600_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,0,7,9,6] [] [] t72600 = true := by
  dsimp only [t72600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112028_ok,t112029_ok,t112030_ok]
  decide +kernel
def t72599 : CertTree := (.conflictDup 3 5 5 7)
theorem t72599_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,9,7,0,6] [] [] t72599 = true := by
  decide +kernel
def t72598 : CertTree := (.conflictDup 0 3 4 6)
theorem t72598_ok : checkTreeNode 11 72 10 [1,2,9,5,8,4,0,7,0,6] [] [] t72598 = true := by
  decide +kernel
def t72597 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72597_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,0,7,0,6] [9] [] t72597 = true := by
  decide +kernel
def t72596 : CertTree := (.branch false t112025 [(2,t112026),(4,t112027)])
theorem t72596_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,7,9,8,6] [] [] t72596 = true := by
  dsimp only [t72596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112025_ok,t112026_ok,t112027_ok]
  decide +kernel
def t72595 : CertTree := (.conflictDup 3 5 8 10)
theorem t72595_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,7,0,8,6] [] [] t72595 = true := by
  decide +kernel
def t72594 : CertTree := (.conflictDup 2 4 8 10)
theorem t72594_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,7,0,8,6] [] [] t72594 = true := by
  decide +kernel
def t72593 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72593_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,7,0,8,6] [9] [] t72593 = true := by
  decide +kernel
def t72592 : CertTree := (.conflictDup 6 8 8 10)
theorem t72592_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,7,8,9,6] [] [] t72592 = true := by
  decide +kernel
def t72591 : CertTree := (.branch false t112022 [(2,t112023),(8,t112024)])
theorem t72591_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,7,8,0,6] [] [] t72591 = true := by
  dsimp only [t72591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112022_ok,t112023_ok,t112024_ok]
  decide +kernel
def t72590 : CertTree := (.conflictDup 1 3 5 7)
theorem t72590_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,7,8,0,6] [] [] t72590 = true := by
  decide +kernel
def t72589 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72589_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,7,8,0,6] [9] [] t72589 = true := by
  decide +kernel
def t72588 : CertTree := (.branch false t112019 [(2,t112020),(7,t112021)])
theorem t72588_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,7,0,9,6] [] [] t72588 = true := by
  dsimp only [t72588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112019_ok,t112020_ok,t112021_ok]
  decide +kernel
def t72587 : CertTree := (.branch false t112016 [(2,t112017),(8,t112018)])
theorem t72587_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,7,9,0,6] [] [] t72587 = true := by
  dsimp only [t72587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112016_ok,t112017_ok,t112018_ok]
  decide +kernel
def t72586 : CertTree := (.conflictDup 1 3 5 7)
theorem t72586_ok : checkTreeNode 11 72 10 [1,2,9,5,8,4,7,0,0,6] [] [] t72586 = true := by
  decide +kernel
def t72585 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72585_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,7,0,0,6] [9] [] t72585 = true := by
  decide +kernel
def t72584 : CertTree := (.branch false t112013 [(2,t112014),(6,t112015)])
theorem t72584_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,0,9,8,6] [] [] t72584 = true := by
  dsimp only [t72584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112013_ok,t112014_ok,t112015_ok]
  decide +kernel
def t72583 : CertTree := (.branch false t112010 [(2,t112011),(7,t112012)])
theorem t72583_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,9,0,8,6] [] [] t72583 = true := by
  dsimp only [t72583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112010_ok,t112011_ok,t112012_ok]
  decide +kernel
def t72582 : CertTree := (.conflictDup 2 4 8 10)
theorem t72582_ok : checkTreeNode 11 72 10 [1,2,9,5,7,4,0,0,8,6] [] [] t72582 = true := by
  decide +kernel
def t72581 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72581_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,0,0,8,6] [9] [] t72581 = true := by
  decide +kernel
def t72580 : CertTree := (.branch false t112007 [(2,t112008),(6,t112009)])
theorem t72580_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,0,8,9,6] [] [] t72580 = true := by
  dsimp only [t72580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112007_ok,t112008_ok,t112009_ok]
  decide +kernel
def t72579 : CertTree := (.branch false t112004 [(2,t112005),(8,t112006)])
theorem t72579_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,9,8,0,6] [] [] t72579 = true := by
  dsimp only [t72579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112004_ok,t112005_ok,t112006_ok]
  decide +kernel
def t72578 : CertTree := (.conflictDup 1 3 4 6)
theorem t72578_ok : checkTreeNode 11 72 10 [1,2,9,5,7,4,0,8,0,6] [] [] t72578 = true := by
  decide +kernel
def t72577 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72577_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,0,8,0,6] [9] [] t72577 = true := by
  decide +kernel
def t72576 : CertTree := (.conflictDup 5 7 8 10)
theorem t72576_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,9,8,6,7] [] [] t72576 = true := by
  decide +kernel
def t72575 : CertTree := (.conflictDup 4 6 8 10)
theorem t72575_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,0,8,6,7] [] [] t72575 = true := by
  decide +kernel
def t72574 : CertTree := (.conflictDup 2 4 7 9)
theorem t72574_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,0,8,6,7] [] [] t72574 = true := by
  decide +kernel
def t72573 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72573_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,0,8,6,7] [9] [] t72573 = true := by
  decide +kernel
def t72572 : CertTree := (.branch false t112001 [(2,t112002),(4,t112003)])
theorem t72572_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,9,6,7] [] [] t72572 = true := by
  dsimp only [t72572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112001_ok,t112002_ok,t112003_ok]
  decide +kernel
def t72571 : CertTree := (.conflictDup 4 6 8 10)
theorem t72571_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,8,0,6,7] [] [] t72571 = true := by
  decide +kernel
def t72570 : CertTree := (.conflictDup 0 3 5 7)
theorem t72570_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,8,0,6,7] [] [] t72570 = true := by
  decide +kernel
def t72569 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72569_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,0,6,7] [9] [] t72569 = true := by
  decide +kernel
def t72568 : CertTree := (.conflictDup 5 7 7 9)
theorem t72568_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,9,7,6,8] [] [] t72568 = true := by
  decide +kernel
def t72567 : CertTree := (.conflictDup 3 5 8 10)
theorem t72567_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,0,7,6,8] [] [] t72567 = true := by
  decide +kernel
def t72566 : CertTree := (.conflictDup 2 4 8 10)
theorem t72566_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,0,7,6,8] [] [] t72566 = true := by
  decide +kernel
def t72565 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72565_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,0,7,6,8] [9] [] t72565 = true := by
  decide +kernel
def t72564 : CertTree := (.branch false t111998 [(2,t111999),(4,t112000)])
theorem t72564_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,7,9,6,8] [] [] t72564 = true := by
  dsimp only [t72564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111998_ok,t111999_ok,t112000_ok]
  decide +kernel
def t72563 : CertTree := (.conflictDup 3 5 8 10)
theorem t72563_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,7,0,6,8] [] [] t72563 = true := by
  decide +kernel
def t72562 : CertTree := (.conflictDup 2 4 8 10)
theorem t72562_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,7,0,6,8] [] [] t72562 = true := by
  decide +kernel
def t72561 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72561_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,7,0,6,8] [9] [] t72561 = true := by
  decide +kernel
def t72560 : CertTree := (.branch false t111995 [(2,t111996),(6,t111997)])
theorem t72560_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,0,9,6,8] [] [] t72560 = true := by
  dsimp only [t72560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111995_ok,t111996_ok,t111997_ok]
  decide +kernel
def t72559 : CertTree := (.branch false t111992 [(2,t111993),(7,t111994)])
theorem t72559_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,9,0,6,8] [] [] t72559 = true := by
  dsimp only [t72559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111992_ok,t111993_ok,t111994_ok]
  decide +kernel
def t72558 : CertTree := (.conflictDup 2 4 8 10)
theorem t72558_ok : checkTreeNode 11 72 10 [1,2,9,5,7,4,0,0,6,8] [] [] t72558 = true := by
  decide +kernel
def t72557 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72557_ok : checkTreeNode 11 72 10 [1,2,0,5,7,4,0,0,6,8] [9] [] t72557 = true := by
  decide +kernel
def t72556 : CertTree := (.conflictDup 6 8 8 10)
theorem t72556_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,9,6,8,7] [] [] t72556 = true := by
  decide +kernel
def t72555 : CertTree := (.conflictDup 3 5 7 9)
theorem t72555_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,0,6,8,7] [] [] t72555 = true := by
  decide +kernel
def t72554 : CertTree := (.conflictDup 2 4 7 9)
theorem t72554_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,0,6,8,7] [] [] t72554 = true := by
  decide +kernel
def t72553 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72553_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,0,6,8,7] [9] [] t72553 = true := by
  decide +kernel
def t72552 : CertTree := (.branch false t111989 [(2,t111990),(4,t111991)])
theorem t72552_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,6,9,7] [] [] t72552 = true := by
  dsimp only [t72552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111989_ok,t111990_ok,t111991_ok]
  decide +kernel
def t72551 : CertTree := (.conflictDup 3 5 6 8)
theorem t72551_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,8,6,0,7] [] [] t72551 = true := by
  decide +kernel
def t72550 : CertTree := (.conflictDup 2 4 6 8)
theorem t72550_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,8,6,0,7] [] [] t72550 = true := by
  decide +kernel
def t72549 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72549_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,8,6,0,7] [9] [] t72549 = true := by
  decide +kernel
def t72548 : CertTree := (.branch false t111986 [(2,t111987),(6,t111988)])
theorem t72548_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,0,6,9,7] [] [] t72548 = true := by
  dsimp only [t72548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111986_ok,t111987_ok,t111988_ok]
  decide +kernel
def t72547 : CertTree := (.conflictDup 3 5 5 7)
theorem t72547_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,9,6,0,7] [] [] t72547 = true := by
  decide +kernel
def t72546 : CertTree := (.conflictDup 0 3 4 6)
theorem t72546_ok : checkTreeNode 11 72 10 [1,2,9,5,8,4,0,6,0,7] [] [] t72546 = true := by
  decide +kernel
def t72545 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72545_ok : checkTreeNode 11 72 10 [1,2,0,5,8,4,0,6,0,7] [9] [] t72545 = true := by
  decide +kernel
def t72544 : CertTree := (.conflictDup 6 8 8 10)
theorem t72544_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,9,6,7,8] [] [] t72544 = true := by
  decide +kernel
def t72543 : CertTree := (.conflictDup 4 6 7 9)
theorem t72543_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,0,6,7,8] [] [] t72543 = true := by
  decide +kernel
def t72542 : CertTree := (.dual 8 [(1,p 0x44839868c520528c2944),(1,p 0x1120e6162948)] [])
theorem t72542_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,0,6,7,8] [] [] t72542 = true := by
  decide +kernel
def t72541 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72541_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,0,6,7,8] [9] [] t72541 = true := by
  decide +kernel
def t72540 : CertTree := (.conflictDup 6 8 8 10)
theorem t72540_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,6,9,8,7] [] [] t72540 = true := by
  decide +kernel
def t72539 : CertTree := (.advance 5 7 t111985)
theorem t72539_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,6,0,8,7] [] [] t72539 = true := by
  dsimp only [t72539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111985_ok]
  decide +kernel
def t72538 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t72538_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,6,0,8,7] [] [] t72538 = true := by
  decide +kernel
def t72537 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72537_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,6,0,8,7] [9] [] t72537 = true := by
  decide +kernel
def t72536 : CertTree := (.advance 5 7 t111984)
theorem t72536_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,6,8,9,7] [] [] t72536 = true := by
  dsimp only [t72536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111984_ok]
  decide +kernel
def t72535 : CertTree := (.conflictDup 3 5 6 8)
theorem t72535_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,6,8,0,7] [] [] t72535 = true := by
  decide +kernel
def t72534 : CertTree := (.conflictDup 2 4 6 8)
theorem t72534_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,6,8,0,7] [] [] t72534 = true := by
  decide +kernel
def t72533 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72533_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,6,8,0,7] [9] [] t72533 = true := by
  decide +kernel
def t72532 : CertTree := (.conflictDup 6 8 8 10)
theorem t72532_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,6,9,7,8] [] [] t72532 = true := by
  decide +kernel
def t72531 : CertTree := (.advance 5 7 t111983)
theorem t72531_ok : checkTreeNode 11 72 10 [1,2,0,5,9,4,6,0,7,8] [] [] t72531 = true := by
  dsimp only [t72531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111983_ok]
  decide +kernel
def t72530 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t72530_ok : checkTreeNode 11 72 10 [1,2,9,5,0,4,6,0,7,8] [] [] t72530 = true := by
  decide +kernel
def t72529 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t72529_ok : checkTreeNode 11 72 10 [1,2,0,5,0,4,6,0,7,8] [9] [] t72529 = true := by
  decide +kernel
def t40295 : CertTree := (.branch false t72613 [(2,t72614),(4,t72615),(6,t72616)])
theorem t40295_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,8,7,6] [] [] t40295 = true := by
  dsimp only [t40295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72613_ok,t72614_ok,t72615_ok,t72616_ok]
  decide +kernel
def t40294 : CertTree := (.branch false t72609 [(2,t72610),(4,t72611),(7,t72612)])
theorem t40294_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,8,0,7,6] [] [] t40294 = true := by
  dsimp only [t40294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72609_ok,t72610_ok,t72611_ok,t72612_ok]
  decide +kernel
def t40293 : CertTree := (.conflictDup 3 5 8 10)
theorem t40293_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,0,0,7,6] [] [] t40293 = true := by
  decide +kernel
def t40292 : CertTree := (.conflictDup 2 4 8 10)
theorem t40292_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,0,0,7,6] [] [] t40292 = true := by
  decide +kernel
def t40291 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t40291_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,0,7,6] [8] [] t40291 = true := by
  decide +kernel
def t40290 : CertTree := (.branch false t72605 [(2,t72606),(4,t72607),(6,t72608)])
theorem t40290_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,7,8,6] [] [] t40290 = true := by
  dsimp only [t40290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72605_ok,t72606_ok,t72607_ok,t72608_ok]
  decide +kernel
def t40289 : CertTree := (.branch false t72601 [(2,t72602),(4,t72603),(8,t72604)])
theorem t40289_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,8,7,0,6] [] [] t40289 = true := by
  dsimp only [t40289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72601_ok,t72602_ok,t72603_ok,t72604_ok]
  decide +kernel
def t40288 : CertTree := (.branch false t72597 [(2,t72598),(6,t72599),(8,t72600)])
theorem t40288_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,0,7,0,6] [] [] t40288 = true := by
  dsimp only [t40288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72597_ok,t72598_ok,t72599_ok,t72600_ok]
  decide +kernel
def t40287 : CertTree := (.dual 4 [(1,p 0xa92941120e61a3148)] [])
theorem t40287_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,0,7,0,6] [] [] t40287 = true := by
  decide +kernel
def t40286 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t40286_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,7,0,6] [8] [] t40286 = true := by
  decide +kernel
def t40285 : CertTree := (.branch false t72593 [(2,t72594),(4,t72595),(7,t72596)])
theorem t40285_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,7,0,8,6] [] [] t40285 = true := by
  dsimp only [t40285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72593_ok,t72594_ok,t72595_ok,t72596_ok]
  decide +kernel
def t40284 : CertTree := (.branch false t72589 [(2,t72590),(4,t72591),(8,t72592)])
theorem t40284_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,7,8,0,6] [] [] t40284 = true := by
  dsimp only [t40284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72589_ok,t72590_ok,t72591_ok,t72592_ok]
  decide +kernel
def t40283 : CertTree := (.branch false t72585 [(2,t72586),(7,t72587),(8,t72588)])
theorem t40283_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,7,0,0,6] [] [] t40283 = true := by
  dsimp only [t40283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72585_ok,t72586_ok,t72587_ok,t72588_ok]
  decide +kernel
def t40282 : CertTree := (.conflictDup 0 3 5 7)
theorem t40282_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,7,0,0,6] [] [] t40282 = true := by
  decide +kernel
def t40281 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40281_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,7,0,0,6] [8] [] t40281 = true := by
  decide +kernel
def t40280 : CertTree := (.branch false t72581 [(2,t72582),(6,t72583),(7,t72584)])
theorem t40280_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,0,0,8,6] [] [] t40280 = true := by
  dsimp only [t40280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72581_ok,t72582_ok,t72583_ok,t72584_ok]
  decide +kernel
def t40279 : CertTree := (.branch false t72577 [(2,t72578),(6,t72579),(8,t72580)])
theorem t40279_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,0,8,0,6] [] [] t40279 = true := by
  dsimp only [t40279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72577_ok,t72578_ok,t72579_ok,t72580_ok]
  decide +kernel
def t40278 : CertTree := (.conflictDup 3 5 5 7)
theorem t40278_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,8,0,0,6] [] [] t40278 = true := by
  decide +kernel
def t40277 : CertTree := (.conflictDup 0 3 4 6)
theorem t40277_ok : checkTreeNode 11 72 9 [1,2,8,5,7,4,0,0,0,6] [] [] t40277 = true := by
  decide +kernel
def t40276 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t40276_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,0,0,0,6] [8] [] t40276 = true := by
  decide +kernel
def t40275 : CertTree := (.branch false t72573 [(2,t72574),(4,t72575),(6,t72576)])
theorem t40275_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,8,6,7] [] [] t40275 = true := by
  dsimp only [t40275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72573_ok,t72574_ok,t72575_ok,t72576_ok]
  decide +kernel
def t40274 : CertTree := (.branch false t72569 [(2,t72570),(4,t72571),(7,t72572)])
theorem t40274_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,8,0,6,7] [] [] t40274 = true := by
  dsimp only [t40274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72569_ok,t72570_ok,t72571_ok,t72572_ok]
  decide +kernel
def t40273 : CertTree := (.conflictDup 3 5 8 10)
theorem t40273_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,0,0,6,7] [] [] t40273 = true := by
  decide +kernel
def t40272 : CertTree := (.conflictDup 2 4 8 10)
theorem t40272_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,0,0,6,7] [] [] t40272 = true := by
  decide +kernel
def t40271 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t40271_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,0,6,7] [8] [] t40271 = true := by
  decide +kernel
def t40270 : CertTree := (.branch false t72565 [(2,t72566),(4,t72567),(6,t72568)])
theorem t40270_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,7,6,8] [] [] t40270 = true := by
  dsimp only [t40270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72565_ok,t72566_ok,t72567_ok,t72568_ok]
  decide +kernel
def t40269 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40269_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,8,7,6,0] [] [] t40269 = true := by
  decide +kernel
def t40268 : CertTree := (.conflictDup 3 5 7 9)
theorem t40268_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,0,7,6,0] [] [] t40268 = true := by
  decide +kernel
def t40267 : CertTree := (.conflictDup 2 4 7 9)
theorem t40267_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,0,7,6,0] [] [] t40267 = true := by
  decide +kernel
def t40266 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t40266_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,7,6,0] [8] [] t40266 = true := by
  decide +kernel
def t40265 : CertTree := (.branch false t72561 [(2,t72562),(4,t72563),(7,t72564)])
theorem t40265_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,7,0,6,8] [] [] t40265 = true := by
  dsimp only [t40265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72561_ok,t72562_ok,t72563_ok,t72564_ok]
  decide +kernel
def t40264 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40264_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,7,8,6,0] [] [] t40264 = true := by
  decide +kernel
def t40263 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40263_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,7,0,6,0] [] [] t40263 = true := by
  decide +kernel
def t40262 : CertTree := (.conflictDup 0 3 5 7)
theorem t40262_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,7,0,6,0] [] [] t40262 = true := by
  decide +kernel
def t40261 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40261_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,7,0,6,0] [8] [] t40261 = true := by
  decide +kernel
def t40260 : CertTree := (.branch false t72557 [(2,t72558),(6,t72559),(7,t72560)])
theorem t40260_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,0,0,6,8] [] [] t40260 = true := by
  dsimp only [t40260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72557_ok,t72558_ok,t72559_ok,t72560_ok]
  decide +kernel
def t40259 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t40259_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,0,8,6,0] [] [] t40259 = true := by
  decide +kernel
def t40258 : CertTree := (.conflictDup 3 5 5 7)
theorem t40258_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,8,0,6,0] [] [] t40258 = true := by
  decide +kernel
def t40257 : CertTree := (.conflictDup 0 3 4 6)
theorem t40257_ok : checkTreeNode 11 72 9 [1,2,8,5,7,4,0,0,6,0] [] [] t40257 = true := by
  decide +kernel
def t40256 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t40256_ok : checkTreeNode 11 72 9 [1,2,0,5,7,4,0,0,6,0] [8] [] t40256 = true := by
  decide +kernel
def t40255 : CertTree := (.branch false t72553 [(2,t72554),(4,t72555),(6,t72556)])
theorem t40255_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,6,8,7] [] [] t40255 = true := by
  dsimp only [t40255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72553_ok,t72554_ok,t72555_ok,t72556_ok]
  decide +kernel
def t40254 : CertTree := (.branch false t72549 [(2,t72550),(4,t72551),(8,t72552)])
theorem t40254_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,8,6,0,7] [] [] t40254 = true := by
  dsimp only [t40254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72549_ok,t72550_ok,t72551_ok,t72552_ok]
  decide +kernel
def t40253 : CertTree := (.branch false t72545 [(2,t72546),(6,t72547),(8,t72548)])
theorem t40253_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,0,6,0,7] [] [] t40253 = true := by
  dsimp only [t40253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72545_ok,t72546_ok,t72547_ok,t72548_ok]
  decide +kernel
def t40252 : CertTree := (.dual 4 [(1,p 0xa92941120e61a3148)] [])
theorem t40252_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,0,6,0,7] [] [] t40252 = true := by
  decide +kernel
def t40251 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t40251_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,6,0,7] [8] [] t40251 = true := by
  decide +kernel
def t40250 : CertTree := (.branch false t72541 [(2,t72542),(4,t72543),(6,t72544)])
theorem t40250_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,6,7,8] [] [] t40250 = true := by
  dsimp only [t40250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72541_ok,t72542_ok,t72543_ok,t72544_ok]
  decide +kernel
def t40249 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40249_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,8,6,7,0] [] [] t40249 = true := by
  decide +kernel
def t40248 : CertTree := (.conflictDup 3 5 7 9)
theorem t40248_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,0,6,7,0] [] [] t40248 = true := by
  decide +kernel
def t40247 : CertTree := (.conflictDup 2 4 7 9)
theorem t40247_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,0,6,7,0] [] [] t40247 = true := by
  decide +kernel
def t40246 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t40246_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,0,6,7,0] [8] [] t40246 = true := by
  decide +kernel
def t40245 : CertTree := (.branch false t72537 [(2,t72538),(4,t72539),(7,t72540)])
theorem t40245_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,6,0,8,7] [] [] t40245 = true := by
  dsimp only [t40245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72537_ok,t72538_ok,t72539_ok,t72540_ok]
  decide +kernel
def t40244 : CertTree := (.branch false t72533 [(2,t72534),(4,t72535),(8,t72536)])
theorem t40244_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,6,8,0,7] [] [] t40244 = true := by
  dsimp only [t40244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72533_ok,t72534_ok,t72535_ok,t72536_ok]
  decide +kernel
def t40243 : CertTree := (.dual 12 [(1,p 0x5552907148309414420834618830c2)] [])
theorem t40243_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,6,0,0,7] [] [] t40243 = true := by
  decide +kernel
def t40242 : CertTree := (.conflictDup 1 3 5 7)
theorem t40242_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,6,0,0,7] [] [] t40242 = true := by
  decide +kernel
def t40241 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t40241_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,6,0,0,7] [8] [] t40241 = true := by
  decide +kernel
def t40240 : CertTree := (.branch false t72529 [(2,t72530),(4,t72531),(7,t72532)])
theorem t40240_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,6,0,7,8] [] [] t40240 = true := by
  dsimp only [t40240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72529_ok,t72530_ok,t72531_ok,t72532_ok]
  decide +kernel
def t40239 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40239_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,6,8,7,0] [] [] t40239 = true := by
  decide +kernel
def t40238 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40238_ok : checkTreeNode 11 72 9 [1,2,0,5,8,4,6,0,7,0] [] [] t40238 = true := by
  decide +kernel
def t40237 : CertTree := (.conflictDup 1 3 5 7)
theorem t40237_ok : checkTreeNode 11 72 9 [1,2,8,5,0,4,6,0,7,0] [] [] t40237 = true := by
  decide +kernel
def t40236 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40236_ok : checkTreeNode 11 72 9 [1,2,0,5,0,4,6,0,7,0] [8] [] t40236 = true := by
  decide +kernel
def t40235 : CertTree := (.conflictDup 3 6 8 10)
theorem t40235_ok : checkTreeNode 11 72 9 [1,2,0,5,6,4,0,0,8,7] [] [] t40235 = true := by
  decide +kernel
def t40234 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t40234_ok : checkTreeNode 11 72 9 [1,2,0,5,6,4,0,8,0,7] [] [] t40234 = true := by
  decide +kernel
def t40233 : CertTree := (.dual 12 [(1,p 0x5552907148309414420834618830c2)] [])
theorem t40233_ok : checkTreeNode 11 72 9 [1,2,0,5,6,4,8,0,0,7] [] [] t40233 = true := by
  decide +kernel
def t40232 : CertTree := (.conflictDup 1 3 4 6)
theorem t40232_ok : checkTreeNode 11 72 9 [1,2,8,5,6,4,0,0,0,7] [] [] t40232 = true := by
  decide +kernel
def t40231 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t40231_ok : checkTreeNode 11 72 9 [1,2,0,5,6,4,0,0,0,7] [8] [] t40231 = true := by
  decide +kernel
def t19367 : CertTree := (.branch false t40291 [(2,t40292),(4,t40293),(6,t40294),(7,t40295)])
theorem t19367_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,0,7,6] [] [] t19367 = true := by
  dsimp only [t19367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40291_ok,t40292_ok,t40293_ok,t40294_ok,t40295_ok]
  decide +kernel
def t19366 : CertTree := (.branch false t40286 [(2,t40287),(4,t40288),(6,t40289),(8,t40290)])
theorem t19366_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,7,0,6] [] [] t19366 = true := by
  dsimp only [t19366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40286_ok,t40287_ok,t40288_ok,t40289_ok,t40290_ok]
  decide +kernel
def t19365 : CertTree := (.branch false t40281 [(2,t40282),(4,t40283),(7,t40284),(8,t40285)])
theorem t19365_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,7,0,0,6] [] [] t19365 = true := by
  dsimp only [t19365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40281_ok,t40282_ok,t40283_ok,t40284_ok,t40285_ok]
  decide +kernel
def t19364 : CertTree := (.branch false t40276 [(2,t40277),(6,t40278),(7,t40279),(8,t40280)])
theorem t19364_ok : checkTreeNode 11 72 8 [1,2,0,5,7,4,0,0,0,6] [] [] t19364 = true := by
  dsimp only [t19364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40276_ok,t40277_ok,t40278_ok,t40279_ok,t40280_ok]
  decide +kernel
def t19363 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t19363_ok : checkTreeNode 11 72 8 [1,2,7,5,0,4,0,0,0,6] [] [] t19363 = true := by
  decide +kernel
def t19362 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t19362_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,0,0,6] [7] [] t19362 = true := by
  decide +kernel
def t19361 : CertTree := (.branch false t40271 [(2,t40272),(4,t40273),(6,t40274),(7,t40275)])
theorem t19361_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,0,6,7] [] [] t19361 = true := by
  dsimp only [t19361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40271_ok,t40272_ok,t40273_ok,t40274_ok,t40275_ok]
  decide +kernel
def t19360 : CertTree := (.branch false t40266 [(2,t40267),(4,t40268),(6,t40269),(9,t40270)])
theorem t19360_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,7,6,0] [] [] t19360 = true := by
  dsimp only [t19360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40266_ok,t40267_ok,t40268_ok,t40269_ok,t40270_ok]
  decide +kernel
def t19359 : CertTree := (.branch false t40261 [(2,t40262),(4,t40263),(7,t40264),(9,t40265)])
theorem t19359_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,7,0,6,0] [] [] t19359 = true := by
  dsimp only [t19359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40261_ok,t40262_ok,t40263_ok,t40264_ok,t40265_ok]
  decide +kernel
def t19358 : CertTree := (.branch false t40256 [(2,t40257),(6,t40258),(7,t40259),(9,t40260)])
theorem t19358_ok : checkTreeNode 11 72 8 [1,2,0,5,7,4,0,0,6,0] [] [] t19358 = true := by
  dsimp only [t19358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40256_ok,t40257_ok,t40258_ok,t40259_ok,t40260_ok]
  decide +kernel
def t19357 : CertTree := (.dual 10000 [(294,p 0xa94a49554739878a520528c2944),(1471,p 0x2a52925511ce61e2948),(588,p 0xa94a4953c7398314a),(294,p 0x2a52924c739c294a),(882,p 0xa94a48739c294a)] [])
theorem t19357_ok : checkTreeNode 11 72 8 [1,2,7,5,0,4,0,0,6,0] [] [] t19357 = true := by
  decide +kernel
def t19356 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t19356_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,0,6,0] [7] [] t19356 = true := by
  decide +kernel
def t19355 : CertTree := (.branch false t40251 [(2,t40252),(4,t40253),(6,t40254),(8,t40255)])
theorem t19355_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,6,0,7] [] [] t19355 = true := by
  dsimp only [t19355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40251_ok,t40252_ok,t40253_ok,t40254_ok,t40255_ok]
  decide +kernel
def t19354 : CertTree := (.branch false t40246 [(2,t40247),(4,t40248),(6,t40249),(9,t40250)])
theorem t19354_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,6,7,0] [] [] t19354 = true := by
  dsimp only [t19354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40246_ok,t40247_ok,t40248_ok,t40249_ok,t40250_ok]
  decide +kernel
def t19353 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19353_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,7,6,0,0] [] [] t19353 = true := by
  decide +kernel
def t19352 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19352_ok : checkTreeNode 11 72 8 [1,2,0,5,7,4,0,6,0,0] [] [] t19352 = true := by
  decide +kernel
def t19351 : CertTree := (.dual 16 [(1,p 0xaaa52504c939878c520628c3144),(1,p 0xaaa5250448398394a),(1,p 0xaaa52503c7398314a),(1,p 0x2a52523c7398314a),(5,p 0x5294)] [])
theorem t19351_ok : checkTreeNode 11 72 8 [1,2,7,5,0,4,0,6,0,0] [] [] t19351 = true := by
  decide +kernel
def t19350 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19350_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,0,6,0,0] [7] [] t19350 = true := by
  decide +kernel
def t19349 : CertTree := (.branch false t40241 [(2,t40242),(4,t40243),(7,t40244),(8,t40245)])
theorem t19349_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,6,0,0,7] [] [] t19349 = true := by
  dsimp only [t19349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40241_ok,t40242_ok,t40243_ok,t40244_ok,t40245_ok]
  decide +kernel
def t19348 : CertTree := (.branch false t40236 [(2,t40237),(4,t40238),(7,t40239),(9,t40240)])
theorem t19348_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,6,0,7,0] [] [] t19348 = true := by
  dsimp only [t19348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40236_ok,t40237_ok,t40238_ok,t40239_ok,t40240_ok]
  decide +kernel
def t19347 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19347_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,6,7,0,0] [] [] t19347 = true := by
  decide +kernel
def t19346 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19346_ok : checkTreeNode 11 72 8 [1,2,0,5,7,4,6,0,0,0] [] [] t19346 = true := by
  decide +kernel
def t19345 : CertTree := (.conflictDup 0 3 5 7)
theorem t19345_ok : checkTreeNode 11 72 8 [1,2,7,5,0,4,6,0,0,0] [] [] t19345 = true := by
  decide +kernel
def t19344 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t19344_ok : checkTreeNode 11 72 8 [1,2,0,5,0,4,6,0,0,0] [7] [] t19344 = true := by
  decide +kernel
def t19343 : CertTree := (.branch false t40231 [(2,t40232),(6,t40233),(7,t40234),(8,t40235)])
theorem t19343_ok : checkTreeNode 11 72 8 [1,2,0,5,6,4,0,0,0,7] [] [] t19343 = true := by
  dsimp only [t19343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40231_ok,t40232_ok,t40233_ok,t40234_ok,t40235_ok]
  decide +kernel
def t19342 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730839441c834618830c2),(834,p 0x294a2239ce),(833,p 0xa5284210)] [])
theorem t19342_ok : checkTreeNode 11 72 8 [1,2,0,5,6,4,0,0,7,0] [] [] t19342 = true := by
  decide +kernel
def t19341 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19341_ok : checkTreeNode 11 72 8 [1,2,0,5,6,4,0,7,0,0] [] [] t19341 = true := by
  decide +kernel
def t19340 : CertTree := (.conflictDup 3 5 5 7)
theorem t19340_ok : checkTreeNode 11 72 8 [1,2,0,5,6,4,7,0,0,0] [] [] t19340 = true := by
  decide +kernel
def t19339 : CertTree := (.conflictDup 0 3 4 6)
theorem t19339_ok : checkTreeNode 11 72 8 [1,2,7,5,6,4,0,0,0,0] [] [] t19339 = true := by
  decide +kernel
def t19338 : CertTree := (.dual 30 [(1,p 0x2aaaaa94730839439c834518828c2),(2,p 0x1555554839839ca2c418820c2),(2,p 0xaaaa9e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t19338_ok : checkTreeNode 11 72 8 [1,2,0,5,6,4,0,0,0,0] [7] [] t19338 = true := by
  decide +kernel
def t7009 : CertTree := (.branch false t19362 [(2,t19363),(4,t19364),(6,t19365),(7,t19366),(8,t19367)])
theorem t7009_ok : checkTreeNode 11 72 7 [1,2,0,5,0,4,0,0,0,6] [] [] t7009 = true := by
  dsimp only [t7009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19362_ok,t19363_ok,t19364_ok,t19365_ok,t19366_ok,t19367_ok]
  decide +kernel
def t7008 : CertTree := (.branch false t19356 [(2,t19357),(4,t19358),(6,t19359),(7,t19360),(9,t19361)])
theorem t7008_ok : checkTreeNode 11 72 7 [1,2,0,5,0,4,0,0,6,0] [] [] t7008 = true := by
  dsimp only [t7008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19356_ok,t19357_ok,t19358_ok,t19359_ok,t19360_ok,t19361_ok]
  decide +kernel
def t7007 : CertTree := (.branch false t19350 [(2,t19351),(4,t19352),(6,t19353),(8,t19354),(9,t19355)])
theorem t7007_ok : checkTreeNode 11 72 7 [1,2,0,5,0,4,0,6,0,0] [] [] t7007 = true := by
  dsimp only [t7007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19350_ok,t19351_ok,t19352_ok,t19353_ok,t19354_ok,t19355_ok]
  decide +kernel
def t7006 : CertTree := (.branch false t19344 [(2,t19345),(4,t19346),(7,t19347),(8,t19348),(9,t19349)])
theorem t7006_ok : checkTreeNode 11 72 7 [1,2,0,5,0,4,6,0,0,0] [] [] t7006 = true := by
  dsimp only [t7006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19344_ok,t19345_ok,t19346_ok,t19347_ok,t19348_ok,t19349_ok]
  decide +kernel
def t7005 : CertTree := (.branch false t19338 [(2,t19339),(6,t19340),(7,t19341),(8,t19342),(9,t19343)])
theorem t7005_ok : checkTreeNode 11 72 7 [1,2,0,5,6,4,0,0,0,0] [] [] t7005 = true := by
  dsimp only [t7005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19338_ok,t19339_ok,t19340_ok,t19341_ok,t19342_ok,t19343_ok]
  decide +kernel
def t7004 : CertTree := (.dual 16 [(1,p 0x155554c939878c520628c3144),(1,p 0x15555448398394a),(1,p 0x155553c7398314a),(1,p 0x155513c7398314a),(5,p 0x5294)] [])
theorem t7004_ok : checkTreeNode 11 72 7 [1,2,6,5,0,4,0,0,0,0] [] [] t7004 = true := by
  decide +kernel
def t7003 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t7003_ok : checkTreeNode 11 72 7 [1,2,0,5,0,4,0,0,0,0] [6] [] t7003 = true := by
  decide +kernel
def t1993 : CertTree := (.branch false t7003 [(2,t7004),(4,t7005),(6,t7006),(7,t7007),(8,t7008),(9,t7009)])
theorem t1993_ok : checkTreeNode 11 72 6 [1,2,0,5,0,4,0,0,0,0] [] [] t1993 = true := by
  dsimp only [t1993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7003_ok,t7004_ok,t7005_ok,t7006_ok,t7007_ok,t7008_ok,t7009_ok]
  decide +kernel
def t1992 : CertTree := (.dual 10002 [(1429,p 0x5554d11ce61a58841842082102),(2857,p 0x55344f1ce6162108),(2857,p 0x154c8420294a)] [])
theorem t1992_ok : checkTreeNode 11 72 6 [1,2,5,0,0,4,0,0,0,0] [] [] t1992 = true := by
  decide +kernel
def t1991 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f34518828c2),(2,p 0xaaaaaa41cc3cd2c418820c2),(2,p 0xaaaa9e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t1991_ok : checkTreeNode 11 72 6 [1,2,0,0,0,4,0,0,0,0] [5] [] t1991 = true := by
  decide +kernel
end Pure11L72
