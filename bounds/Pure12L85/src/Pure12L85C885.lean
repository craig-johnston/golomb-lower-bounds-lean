import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211101 : CertTree := (.conflictDup 0 4 8 10)
theorem t211101_ok : checkTreeNode 12 85 18 [2,1,12,7,11,10,6,8,17,5,4] [] [] t211101 = true := by
  decide +kernel
def t211100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211100_ok : checkTreeNode 12 85 18 [2,1,12,7,11,10,6,8,0,5,4] [17] [] t211100 = true := by
  decide +kernel
def t210826 : CertTree := (.branch false t211100 [(8,t211101)])
theorem t210826_ok : checkTreeNode 12 85 17 [2,1,12,7,11,10,6,8,0,5,4] [] [] t210826 = true := by
  dsimp only [t210826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211100_ok,t211101_ok]
  decide +kernel
def t209966 : CertTree := (.advance 5 7 t210826)
theorem t209966_ok : checkTreeNode 12 85 16 [2,1,12,7,11,10,6,8,0,5,4] [] [] t209966 = true := by
  dsimp only [t209966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210826_ok]
  decide +kernel
def t209965 : CertTree := (.conflictDup 1 3 8 10)
theorem t209965_ok : checkTreeNode 12 85 16 [2,1,15,10,8,6,7,12,11,5,4] [] [] t209965 = true := by
  decide +kernel
def t209964 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209964_ok : checkTreeNode 12 85 16 [2,1,0,10,8,6,7,12,11,5,4] [15] [] t209964 = true := by
  decide +kernel
def t207112 : CertTree := (.advance 0 3 t209966)
theorem t207112_ok : checkTreeNode 12 85 15 [2,1,12,7,11,10,6,8,0,5,4] [] [] t207112 = true := by
  dsimp only [t207112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209966_ok]
  decide +kernel
def t207111 : CertTree := (.branch false t209964 [(2,t209965)])
theorem t207111_ok : checkTreeNode 12 85 15 [2,1,0,10,8,6,7,12,11,5,4] [] [] t207111 = true := by
  dsimp only [t207111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209964_ok,t209965_ok]
  decide +kernel
def t199013 : CertTree := (.advance 6 8 t207112)
theorem t199013_ok : checkTreeNode 12 85 14 [2,1,12,7,11,10,6,8,0,5,4] [] [] t199013 = true := by
  dsimp only [t199013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207112_ok]
  decide +kernel
def t199012 : CertTree := (.conflictDup 1 4 8 11)
theorem t199012_ok : checkTreeNode 12 85 14 [2,1,13,7,11,8,6,10,12,5,4] [] [] t199012 = true := by
  decide +kernel
def t199011 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199011_ok : checkTreeNode 12 85 14 [2,1,0,7,11,8,6,10,12,5,4] [13] [] t199011 = true := by
  decide +kernel
def t199010 : CertTree := (.conflictDup 4 7 7 10)
theorem t199010_ok : checkTreeNode 12 85 14 [2,1,0,10,11,6,8,13,7,5,4] [] [] t199010 = true := by
  decide +kernel
def t199009 : CertTree := (.conflictDup 0 3 8 11)
theorem t199009_ok : checkTreeNode 12 85 14 [2,1,13,10,11,6,8,0,7,5,4] [] [] t199009 = true := by
  decide +kernel
def t199008 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199008_ok : checkTreeNode 12 85 14 [2,1,0,10,11,6,8,0,7,5,4] [13] [] t199008 = true := by
  decide +kernel
def t199007 : CertTree := (.conflictDup 3 5 5 7)
theorem t199007_ok : checkTreeNode 12 85 14 [2,1,0,11,8,6,13,10,7,5,4] [] [] t199007 = true := by
  decide +kernel
def t199006 : CertTree := (.conflictDup 0 3 8 11)
theorem t199006_ok : checkTreeNode 12 85 14 [2,1,13,11,8,6,0,10,7,5,4] [] [] t199006 = true := by
  decide +kernel
def t199005 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199005_ok : checkTreeNode 12 85 14 [2,1,0,11,8,6,0,10,7,5,4] [13] [] t199005 = true := by
  decide +kernel
def t199004 : CertTree := (.conflictDup 4 7 7 10)
theorem t199004_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,11,13,7,5,4] [] [] t199004 = true := by
  decide +kernel
def t199003 : CertTree := (.conflictDup 0 3 8 11)
theorem t199003_ok : checkTreeNode 12 85 14 [2,1,13,10,8,6,11,0,7,5,4] [] [] t199003 = true := by
  decide +kernel
def t199002 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199002_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,11,0,7,5,4] [13] [] t199002 = true := by
  decide +kernel
def t199001 : CertTree := (.conflictDup 0 4 8 11)
theorem t199001_ok : checkTreeNode 12 85 14 [2,1,11,8,0,6,10,7,13,5,4] [] [] t199001 = true := by
  decide +kernel
def t199000 : CertTree := (.conflictDup 2 4 4 6)
theorem t199000_ok : checkTreeNode 12 85 14 [2,1,11,8,13,6,10,7,0,5,4] [] [] t199000 = true := by
  decide +kernel
def t198999 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198999_ok : checkTreeNode 12 85 14 [2,1,11,8,0,6,10,7,0,5,4] [13] [] t198999 = true := by
  decide +kernel
def t198998 : CertTree := (.advance 4 6 t207111)
theorem t198998_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,7,12,11,5,4] [] [] t198998 = true := by
  dsimp only [t198998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207111_ok]
  decide +kernel
def t180868 : CertTree := (.conflictDup 3 5 6 8)
theorem t180868_ok : checkTreeNode 12 85 13 [2,1,0,7,11,10,6,12,8,5,4] [] [] t180868 = true := by
  decide +kernel
def t180867 : CertTree := (.conflictDup 1 3 8 10)
theorem t180867_ok : checkTreeNode 12 85 13 [2,1,12,7,11,10,6,0,8,5,4] [] [] t180867 = true := by
  decide +kernel
def t180866 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180866_ok : checkTreeNode 12 85 13 [2,1,0,7,11,10,6,0,8,5,4] [12] [] t180866 = true := by
  decide +kernel
def t180865 : CertTree := (.conflictDup 4 6 8 11)
theorem t180865_ok : checkTreeNode 12 85 13 [2,1,0,7,11,10,6,8,12,5,4] [] [] t180865 = true := by
  decide +kernel
def t180864 : CertTree := (.advance 1 3 t199013)
theorem t180864_ok : checkTreeNode 12 85 13 [2,1,12,7,11,10,6,8,0,5,4] [] [] t180864 = true := by
  dsimp only [t180864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199013_ok]
  decide +kernel
def t180863 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180863_ok : checkTreeNode 12 85 13 [2,1,0,7,11,10,6,8,0,5,4] [12] [] t180863 = true := by
  decide +kernel
def t180862 : CertTree := (.conflictDup 4 7 7 11)
theorem t180862_ok : checkTreeNode 12 85 13 [2,1,0,7,10,12,6,8,11,5,4] [] [] t180862 = true := by
  decide +kernel
def t180861 : CertTree := (.conflictDup 1 4 8 11)
theorem t180861_ok : checkTreeNode 12 85 13 [2,1,12,7,10,0,6,8,11,5,4] [] [] t180861 = true := by
  decide +kernel
def t180860 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180860_ok : checkTreeNode 12 85 13 [2,1,0,7,10,0,6,8,11,5,4] [12] [] t180860 = true := by
  decide +kernel
def t180859 : CertTree := (.conflictDup 3 5 8 11)
theorem t180859_ok : checkTreeNode 12 85 13 [2,1,0,7,12,8,6,11,10,5,4] [] [] t180859 = true := by
  decide +kernel
def t180858 : CertTree := (.conflictDup 2 4 8 11)
theorem t180858_ok : checkTreeNode 12 85 13 [2,1,12,7,0,8,6,11,10,5,4] [] [] t180858 = true := by
  decide +kernel
def t180857 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180857_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,6,11,10,5,4] [12] [] t180857 = true := by
  decide +kernel
def t180856 : CertTree := (.branch false t199011 [(2,t199012)])
theorem t180856_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,6,10,12,5,4] [] [] t180856 = true := by
  dsimp only [t180856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199011_ok,t199012_ok]
  decide +kernel
def t180855 : CertTree := (.conflictDup 2 4 4 6)
theorem t180855_ok : checkTreeNode 12 85 13 [2,1,12,7,11,8,6,10,0,5,4] [] [] t180855 = true := by
  decide +kernel
def t180854 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180854_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,6,10,0,5,4] [12] [] t180854 = true := by
  decide +kernel
def t180853 : CertTree := (.conflictDup 4 6 6 8)
theorem t180853_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,6,12,11,5,4] [] [] t180853 = true := by
  decide +kernel
def t180852 : CertTree := (.conflictDup 1 4 8 11)
theorem t180852_ok : checkTreeNode 12 85 13 [2,1,12,7,10,8,6,0,11,5,4] [] [] t180852 = true := by
  decide +kernel
def t180851 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180851_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,6,0,11,5,4] [12] [] t180851 = true := by
  decide +kernel
def t180850 : CertTree := (.conflictDup 5 7 8 10)
theorem t180850_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,6,10,12,5,4] [] [] t180850 = true := by
  decide +kernel
def t180849 : CertTree := (.conflictDup 2 5 5 8)
theorem t180849_ok : checkTreeNode 12 85 13 [2,1,12,7,8,11,6,10,0,5,4] [] [] t180849 = true := by
  decide +kernel
def t180848 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180848_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,6,10,0,5,4] [12] [] t180848 = true := by
  decide +kernel
def t180847 : CertTree := (.conflictDup 6 8 8 10)
theorem t180847_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,6,11,12,5,4] [] [] t180847 = true := by
  decide +kernel
def t180846 : CertTree := (.conflictDup 2 5 5 8)
theorem t180846_ok : checkTreeNode 12 85 13 [2,1,12,7,8,10,6,11,0,5,4] [] [] t180846 = true := by
  decide +kernel
def t180845 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180845_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,6,11,0,5,4] [12] [] t180845 = true := by
  decide +kernel
def t180844 : CertTree := (.branch false t199008 [(2,t199009),(7,t199010)])
theorem t180844_ok : checkTreeNode 12 85 13 [2,1,0,10,11,6,8,0,7,5,4] [] [] t180844 = true := by
  dsimp only [t180844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199008_ok,t199009_ok,t199010_ok]
  decide +kernel
def t180843 : CertTree := (.branch false t199005 [(2,t199006),(6,t199007)])
theorem t180843_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,0,10,7,5,4] [] [] t180843 = true := by
  dsimp only [t180843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199005_ok,t199006_ok,t199007_ok]
  decide +kernel
def t180842 : CertTree := (.branch false t199002 [(2,t199003),(7,t199004)])
theorem t180842_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,11,0,7,5,4] [] [] t180842 = true := by
  dsimp only [t180842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199002_ok,t199003_ok,t199004_ok]
  decide +kernel
def t180841 : CertTree := (.conflictDup 6 8 8 10)
theorem t180841_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,10,7,12,5,4] [] [] t180841 = true := by
  decide +kernel
def t180840 : CertTree := (.conflictDup 2 4 5 8)
theorem t180840_ok : checkTreeNode 12 85 13 [2,1,12,11,8,6,10,7,0,5,4] [] [] t180840 = true := by
  decide +kernel
def t180839 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180839_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,10,7,0,5,4] [12] [] t180839 = true := by
  decide +kernel
def t180838 : CertTree := (.branch false t198999 [(4,t199000),(8,t199001)])
theorem t180838_ok : checkTreeNode 12 85 13 [2,1,11,8,0,6,10,7,0,5,4] [] [] t180838 = true := by
  dsimp only [t180838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198999_ok,t199000_ok,t199001_ok]
  decide +kernel
def t180837 : CertTree := (.conflictDup 3 6 7 11)
theorem t180837_ok : checkTreeNode 12 85 13 [2,1,0,10,12,6,7,8,11,5,4] [] [] t180837 = true := by
  decide +kernel
def t180836 : CertTree := (.conflictDup 0 3 6 8)
theorem t180836_ok : checkTreeNode 12 85 13 [2,1,12,10,0,6,7,8,11,5,4] [] [] t180836 = true := by
  decide +kernel
def t180835 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180835_ok : checkTreeNode 12 85 13 [2,1,0,10,0,6,7,8,11,5,4] [12] [] t180835 = true := by
  decide +kernel
def t180834 : CertTree := (.conflictDup 4 7 8 11)
theorem t180834_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,7,10,12,5,4] [] [] t180834 = true := by
  decide +kernel
def t180833 : CertTree := (.conflictDup 2 4 5 8)
theorem t180833_ok : checkTreeNode 12 85 13 [2,1,12,11,8,6,7,10,0,5,4] [] [] t180833 = true := by
  decide +kernel
def t180832 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180832_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,7,10,0,5,4] [12] [] t180832 = true := by
  decide +kernel
def t180831 : CertTree := (.advance 5 7 t198998)
theorem t180831_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,7,12,11,5,4] [] [] t180831 = true := by
  dsimp only [t180831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198998_ok]
  decide +kernel
def t180830 : CertTree := (.conflictDup 1 3 5 7)
theorem t180830_ok : checkTreeNode 12 85 13 [2,1,12,10,8,6,7,0,11,5,4] [] [] t180830 = true := by
  decide +kernel
def t180829 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180829_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,7,0,11,5,4] [12] [] t180829 = true := by
  decide +kernel
def t180828 : CertTree := (.conflictDup 3 6 7 10)
theorem t180828_ok : checkTreeNode 12 85 13 [2,1,0,8,12,6,7,11,10,5,4] [] [] t180828 = true := by
  decide +kernel
def t180827 : CertTree := (.conflictDup 0 3 8 10)
theorem t180827_ok : checkTreeNode 12 85 13 [2,1,12,8,0,6,7,11,10,5,4] [] [] t180827 = true := by
  decide +kernel
def t180826 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180826_ok : checkTreeNode 12 85 13 [2,1,0,8,0,6,7,11,10,5,4] [12] [] t180826 = true := by
  decide +kernel
def t180825 : CertTree := (.conflictDup 3 5 8 11)
theorem t180825_ok : checkTreeNode 12 85 13 [2,1,0,8,12,6,7,10,11,5,4] [] [] t180825 = true := by
  decide +kernel
def t180824 : CertTree := (.conflictDup 2 4 8 11)
theorem t180824_ok : checkTreeNode 12 85 13 [2,1,12,8,0,6,7,10,11,5,4] [] [] t180824 = true := by
  decide +kernel
def t180823 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180823_ok : checkTreeNode 12 85 13 [2,1,0,8,0,6,7,10,11,5,4] [12] [] t180823 = true := by
  decide +kernel
def t149725 : CertTree := (.conflictDup 5 7 8 11)
theorem t149725_ok : checkTreeNode 12 85 12 [2,1,0,7,0,11,6,10,8,5,4] [] [] t149725 = true := by
  decide +kernel
def t149724 : CertTree := (.conflictDup 3 5 7 9)
theorem t149724_ok : checkTreeNode 12 85 12 [2,1,0,7,11,0,6,10,8,5,4] [] [] t149724 = true := by
  decide +kernel
def t149723 : CertTree := (.conflictDup 2 4 7 9)
theorem t149723_ok : checkTreeNode 12 85 12 [2,1,11,7,0,0,6,10,8,5,4] [] [] t149723 = true := by
  decide +kernel
def t149722 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t149722_ok : checkTreeNode 12 85 12 [2,1,0,7,0,0,6,10,8,5,4] [11] [] t149722 = true := by
  decide +kernel
def t149721 : CertTree := (.conflictDup 6 8 8 11)
theorem t149721_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,11,8,5,4] [] [] t149721 = true := by
  decide +kernel
def t149720 : CertTree := (.branch false t180866 [(2,t180867),(7,t180868)])
theorem t149720_ok : checkTreeNode 12 85 12 [2,1,0,7,11,10,6,0,8,5,4] [] [] t149720 = true := by
  dsimp only [t149720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180866_ok,t180867_ok,t180868_ok]
  decide +kernel
def t149719 : CertTree := (.dual 10000 [(3333,p 0x132107162948),(3334,p 0x294a)] [])
theorem t149719_ok : checkTreeNode 12 85 12 [2,1,11,7,0,10,6,0,8,5,4] [] [] t149719 = true := by
  decide +kernel
def t149718 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149718_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,0,8,5,4] [11] [] t149718 = true := by
  decide +kernel
def t149717 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t149717_ok : checkTreeNode 12 85 12 [2,1,0,7,0,11,6,8,10,5,4] [] [] t149717 = true := by
  decide +kernel
def t149716 : CertTree := (.conflictDup 3 5 7 9)
theorem t149716_ok : checkTreeNode 12 85 12 [2,1,0,7,11,0,6,8,10,5,4] [] [] t149716 = true := by
  decide +kernel
def t149715 : CertTree := (.conflictDup 1 4 8 11)
theorem t149715_ok : checkTreeNode 12 85 12 [2,1,11,7,0,0,6,8,10,5,4] [] [] t149715 = true := by
  decide +kernel
def t149714 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t149714_ok : checkTreeNode 12 85 12 [2,1,0,7,0,0,6,8,10,5,4] [11] [] t149714 = true := by
  decide +kernel
def t149713 : CertTree := (.conflictDup 5 7 8 10)
theorem t149713_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,8,11,5,4] [] [] t149713 = true := by
  decide +kernel
def t149712 : CertTree := (.branch false t180863 [(2,t180864),(8,t180865)])
theorem t149712_ok : checkTreeNode 12 85 12 [2,1,0,7,11,10,6,8,0,5,4] [] [] t149712 = true := by
  dsimp only [t149712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180863_ok,t180864_ok,t180865_ok]
  decide +kernel
def t149711 : CertTree := (.conflictDup 0 3 6 8)
theorem t149711_ok : checkTreeNode 12 85 12 [2,1,11,7,0,10,6,8,0,5,4] [] [] t149711 = true := by
  decide +kernel
def t149710 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149710_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,8,0,5,4] [11] [] t149710 = true := by
  decide +kernel
def t149709 : CertTree := (.branch false t180860 [(2,t180861),(5,t180862)])
theorem t149709_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,6,8,11,5,4] [] [] t149709 = true := by
  dsimp only [t149709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180860_ok,t180861_ok,t180862_ok]
  decide +kernel
def t149708 : CertTree := (.conflictDup 3 5 5 7)
theorem t149708_ok : checkTreeNode 12 85 12 [2,1,0,7,10,11,6,8,0,5,4] [] [] t149708 = true := by
  decide +kernel
def t149707 : CertTree := (.conflictDup 0 3 6 8)
theorem t149707_ok : checkTreeNode 12 85 12 [2,1,11,7,10,0,6,8,0,5,4] [] [] t149707 = true := by
  decide +kernel
def t149706 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149706_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,6,8,0,5,4] [11] [] t149706 = true := by
  decide +kernel
def t149705 : CertTree := (.branch false t180857 [(2,t180858),(4,t180859)])
theorem t149705_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,6,11,10,5,4] [] [] t149705 = true := by
  dsimp only [t149705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180857_ok,t180858_ok,t180859_ok]
  decide +kernel
def t149704 : CertTree := (.conflictDup 4 6 8 11)
theorem t149704_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,6,0,10,5,4] [] [] t149704 = true := by
  decide +kernel
def t149703 : CertTree := (.conflictDup 1 4 8 11)
theorem t149703_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,6,0,10,5,4] [] [] t149703 = true := by
  decide +kernel
def t149702 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149702_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,6,0,10,5,4] [11] [] t149702 = true := by
  decide +kernel
def t149701 : CertTree := (.conflictDup 6 8 8 10)
theorem t149701_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,6,10,11,5,4] [] [] t149701 = true := by
  decide +kernel
def t149700 : CertTree := (.branch false t180854 [(2,t180855),(8,t180856)])
theorem t149700_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,6,10,0,5,4] [] [] t149700 = true := by
  dsimp only [t149700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180854_ok,t180855_ok,t180856_ok]
  decide +kernel
def t149699 : CertTree := (.conflictDup 0 3 5 7)
theorem t149699_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,6,10,0,5,4] [] [] t149699 = true := by
  decide +kernel
def t149698 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149698_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,6,10,0,5,4] [11] [] t149698 = true := by
  decide +kernel
def t149697 : CertTree := (.branch false t180851 [(2,t180852),(7,t180853)])
theorem t149697_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,6,0,11,5,4] [] [] t149697 = true := by
  dsimp only [t149697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180851_ok,t180852_ok,t180853_ok]
  decide +kernel
def t149696 : CertTree := (.conflictDup 3 5 6 8)
theorem t149696_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,6,11,0,5,4] [] [] t149696 = true := by
  decide +kernel
def t149695 : CertTree := (.conflictDup 0 3 5 7)
theorem t149695_ok : checkTreeNode 12 85 12 [2,1,11,7,10,8,6,0,0,5,4] [] [] t149695 = true := by
  decide +kernel
def t149694 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149694_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,6,0,0,5,4] [11] [] t149694 = true := by
  decide +kernel
def t149693 : CertTree := (.conflictDup 6 8 8 10)
theorem t149693_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,6,10,11,5,4] [] [] t149693 = true := by
  decide +kernel
def t149692 : CertTree := (.branch false t180848 [(2,t180849),(8,t180850)])
theorem t149692_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,6,10,0,5,4] [] [] t149692 = true := by
  dsimp only [t149692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180848_ok,t180849_ok,t180850_ok]
  decide +kernel
def t149691 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t149691_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,6,10,0,5,4] [] [] t149691 = true := by
  decide +kernel
def t149690 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149690_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,6,10,0,5,4] [11] [] t149690 = true := by
  decide +kernel
def t149689 : CertTree := (.conflictDup 5 7 8 10)
theorem t149689_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,6,0,11,5,4] [] [] t149689 = true := by
  decide +kernel
def t149688 : CertTree := (.branch false t180845 [(2,t180846),(8,t180847)])
theorem t149688_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,6,11,0,5,4] [] [] t149688 = true := by
  dsimp only [t149688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180845_ok,t180846_ok,t180847_ok]
  decide +kernel
def t149687 : CertTree := (.conflictDup 2 4 4 6)
theorem t149687_ok : checkTreeNode 12 85 12 [2,1,11,7,8,10,6,0,0,5,4] [] [] t149687 = true := by
  decide +kernel
def t149686 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149686_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,6,0,0,5,4] [11] [] t149686 = true := by
  decide +kernel
def t149685 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t149685_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,8,11,7,5,4] [] [] t149685 = true := by
  decide +kernel
def t149684 : CertTree := (.advance 8 10 t180844)
theorem t149684_ok : checkTreeNode 12 85 12 [2,1,0,10,11,6,8,0,7,5,4] [] [] t149684 = true := by
  dsimp only [t149684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180844_ok]
  decide +kernel
def t149683 : CertTree := (.conflictDup 1 3 8 10)
theorem t149683_ok : checkTreeNode 12 85 12 [2,1,11,10,0,6,8,0,7,5,4] [] [] t149683 = true := by
  decide +kernel
def t149682 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149682_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,8,0,7,5,4] [11] [] t149682 = true := by
  decide +kernel
def t149681 : CertTree := (.conflictDup 5 7 7 9)
theorem t149681_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,11,10,7,5,4] [] [] t149681 = true := by
  decide +kernel
def t149680 : CertTree := (.advance 8 10 t180843)
theorem t149680_ok : checkTreeNode 12 85 12 [2,1,0,11,8,6,0,10,7,5,4] [] [] t149680 = true := by
  dsimp only [t149680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180843_ok]
  decide +kernel
def t149679 : CertTree := (.conflictDup 1 3 8 10)
theorem t149679_ok : checkTreeNode 12 85 12 [2,1,11,0,8,6,0,10,7,5,4] [] [] t149679 = true := by
  decide +kernel
def t149678 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149678_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,0,10,7,5,4] [11] [] t149678 = true := by
  decide +kernel
def t149677 : CertTree := (.conflictDup 3 5 7 9)
theorem t149677_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,0,11,7,5,4] [] [] t149677 = true := by
  decide +kernel
def t149676 : CertTree := (.advance 8 10 t180842)
theorem t149676_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,11,0,7,5,4] [] [] t149676 = true := by
  dsimp only [t149676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180842_ok]
  decide +kernel
def t149675 : CertTree := (.conflictDup 1 3 8 10)
theorem t149675_ok : checkTreeNode 12 85 12 [2,1,11,10,8,6,0,0,7,5,4] [] [] t149675 = true := by
  decide +kernel
def t149674 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t149674_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,0,0,7,5,4] [11] [] t149674 = true := by
  decide +kernel
def t149673 : CertTree := (.conflictDup 5 7 7 9)
theorem t149673_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,11,10,7,5,4] [] [] t149673 = true := by
  decide +kernel
def t149672 : CertTree := (.conflictDup 4 6 7 9)
theorem t149672_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,0,10,7,5,4] [] [] t149672 = true := by
  decide +kernel
def t149671 : CertTree := (.conflictDup 1 3 8 10)
theorem t149671_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,0,10,7,5,4] [] [] t149671 = true := by
  decide +kernel
def t149670 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149670_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,0,10,7,5,4] [11] [] t149670 = true := by
  decide +kernel
def t149669 : CertTree := (.conflictDup 5 7 8 11)
theorem t149669_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,11,7,8,5,4] [] [] t149669 = true := by
  decide +kernel
def t149668 : CertTree := (.conflictDup 4 6 8 11)
theorem t149668_ok : checkTreeNode 12 85 12 [2,1,0,10,11,6,0,7,8,5,4] [] [] t149668 = true := by
  decide +kernel
def t149667 : CertTree := (.conflictDup 0 4 7 11)
theorem t149667_ok : checkTreeNode 12 85 12 [2,1,11,10,0,6,0,7,8,5,4] [] [] t149667 = true := by
  decide +kernel
def t149666 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149666_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,0,7,8,5,4] [11] [] t149666 = true := by
  decide +kernel
def t149665 : CertTree := (.conflictDup 4 6 8 10)
theorem t149665_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,8,7,11,5,4] [] [] t149665 = true := by
  decide +kernel
def t149664 : CertTree := (.conflictDup 3 5 5 8)
theorem t149664_ok : checkTreeNode 12 85 12 [2,1,0,11,10,6,8,7,0,5,4] [] [] t149664 = true := by
  decide +kernel
def t149663 : CertTree := (.conflictDup 0 3 5 7)
theorem t149663_ok : checkTreeNode 12 85 12 [2,1,11,0,10,6,8,7,0,5,4] [] [] t149663 = true := by
  decide +kernel
def t149662 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149662_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,8,7,0,5,4] [11] [] t149662 = true := by
  decide +kernel
def t149661 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t149661_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,8,7,11,5,4] [] [] t149661 = true := by
  decide +kernel
def t149660 : CertTree := (.conflictDup 3 5 5 8)
theorem t149660_ok : checkTreeNode 12 85 12 [2,1,0,10,11,6,8,7,0,5,4] [] [] t149660 = true := by
  decide +kernel
def t149659 : CertTree := (.conflictDup 2 4 5 8)
theorem t149659_ok : checkTreeNode 12 85 12 [2,1,11,10,0,6,8,7,0,5,4] [] [] t149659 = true := by
  decide +kernel
def t149658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149658_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,8,7,0,5,4] [11] [] t149658 = true := by
  decide +kernel
def t149657 : CertTree := (.conflictDup 5 7 7 9)
theorem t149657_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,11,7,10,5,4] [] [] t149657 = true := by
  decide +kernel
def t149656 : CertTree := (.conflictDup 3 5 8 11)
theorem t149656_ok : checkTreeNode 12 85 12 [2,1,0,11,8,6,0,7,10,5,4] [] [] t149656 = true := by
  decide +kernel
def t149655 : CertTree := (.conflictDup 0 3 4 6)
theorem t149655_ok : checkTreeNode 12 85 12 [2,1,11,0,8,6,0,7,10,5,4] [] [] t149655 = true := by
  decide +kernel
def t149654 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t149654_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,0,7,10,5,4] [11] [] t149654 = true := by
  decide +kernel
def t149653 : CertTree := (.conflictDup 5 7 8 10)
theorem t149653_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,10,7,11,5,4] [] [] t149653 = true := by
  decide +kernel
def t149652 : CertTree := (.branch false t180839 [(2,t180840),(8,t180841)])
theorem t149652_ok : checkTreeNode 12 85 12 [2,1,0,11,8,6,10,7,0,5,4] [] [] t149652 = true := by
  dsimp only [t149652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180839_ok,t180840_ok,t180841_ok]
  decide +kernel
def t149651 : CertTree := (.conflictDup 0 3 4 6)
theorem t149651_ok : checkTreeNode 12 85 12 [2,1,11,0,8,6,10,7,0,5,4] [] [] t149651 = true := by
  decide +kernel
def t149650 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149650_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,10,7,0,5,4] [11] [] t149650 = true := by
  decide +kernel
def t149649 : CertTree := (.conflictDup 3 5 7 9)
theorem t149649_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,0,7,11,5,4] [] [] t149649 = true := by
  decide +kernel
def t149648 : CertTree := (.conflictDup 3 5 6 8)
theorem t149648_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,11,7,0,5,4] [] [] t149648 = true := by
  decide +kernel
def t149647 : CertTree := (.conflictDup 0 3 4 6)
theorem t149647_ok : checkTreeNode 12 85 12 [2,1,11,10,8,6,0,7,0,5,4] [] [] t149647 = true := by
  decide +kernel
def t149646 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149646_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,0,7,0,5,4] [11] [] t149646 = true := by
  decide +kernel
def t149645 : CertTree := (.conflictDup 5 7 7 9)
theorem t149645_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,11,7,10,5,4] [] [] t149645 = true := by
  decide +kernel
def t149644 : CertTree := (.conflictDup 3 5 8 11)
theorem t149644_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,0,7,10,5,4] [] [] t149644 = true := by
  decide +kernel
def t149643 : CertTree := (.conflictDup 2 4 8 11)
theorem t149643_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,0,7,10,5,4] [] [] t149643 = true := by
  decide +kernel
def t149642 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149642_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,0,7,10,5,4] [11] [] t149642 = true := by
  decide +kernel
def t149641 : CertTree := (.conflictDup 5 7 8 10)
theorem t149641_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,10,7,11,5,4] [] [] t149641 = true := by
  decide +kernel
def t149640 : CertTree := (.conflictDup 4 6 6 8)
theorem t149640_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,10,7,0,5,4] [] [] t149640 = true := by
  decide +kernel
def t149639 : CertTree := (.advance 1 3 t180838)
theorem t149639_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,10,7,0,5,4] [] [] t149639 = true := by
  dsimp only [t149639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180838_ok]
  decide +kernel
def t149638 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149638_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,10,7,0,5,4] [11] [] t149638 = true := by
  decide +kernel
def t149637 : CertTree := (.conflictDup 4 6 8 10)
theorem t149637_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,0,7,11,5,4] [] [] t149637 = true := by
  decide +kernel
def t149636 : CertTree := (.conflictDup 3 5 6 8)
theorem t149636_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,11,7,0,5,4] [] [] t149636 = true := by
  decide +kernel
def t149635 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t149635_ok : checkTreeNode 12 85 12 [2,1,11,8,10,6,0,7,0,5,4] [] [] t149635 = true := by
  decide +kernel
def t149634 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149634_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,0,7,0,5,4] [11] [] t149634 = true := by
  decide +kernel
def t149633 : CertTree := (.conflictDup 4 6 8 10)
theorem t149633_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,7,8,11,5,4] [] [] t149633 = true := by
  decide +kernel
def t149632 : CertTree := (.conflictDup 3 5 5 8)
theorem t149632_ok : checkTreeNode 12 85 12 [2,1,0,11,10,6,7,8,0,5,4] [] [] t149632 = true := by
  decide +kernel
def t149631 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t149631_ok : checkTreeNode 12 85 12 [2,1,11,0,10,6,7,8,0,5,4] [] [] t149631 = true := by
  decide +kernel
def t149630 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149630_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,7,8,0,5,4] [11] [] t149630 = true := by
  decide +kernel
def t149629 : CertTree := (.branch false t180835 [(2,t180836),(4,t180837)])
theorem t149629_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,7,8,11,5,4] [] [] t149629 = true := by
  dsimp only [t149629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180835_ok,t180836_ok,t180837_ok]
  decide +kernel
def t149628 : CertTree := (.conflictDup 3 5 5 8)
theorem t149628_ok : checkTreeNode 12 85 12 [2,1,0,10,11,6,7,8,0,5,4] [] [] t149628 = true := by
  decide +kernel
def t149627 : CertTree := (.conflictDup 2 4 5 8)
theorem t149627_ok : checkTreeNode 12 85 12 [2,1,11,10,0,6,7,8,0,5,4] [] [] t149627 = true := by
  decide +kernel
def t149626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149626_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,7,8,0,5,4] [11] [] t149626 = true := by
  decide +kernel
def t149625 : CertTree := (.conflictDup 4 7 7 9)
theorem t149625_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,7,11,10,5,4] [] [] t149625 = true := by
  decide +kernel
def t149624 : CertTree := (.conflictDup 3 5 8 11)
theorem t149624_ok : checkTreeNode 12 85 12 [2,1,0,11,8,6,7,0,10,5,4] [] [] t149624 = true := by
  decide +kernel
def t149623 : CertTree := (.conflictDup 0 3 4 6)
theorem t149623_ok : checkTreeNode 12 85 12 [2,1,11,0,8,6,7,0,10,5,4] [] [] t149623 = true := by
  decide +kernel
def t149622 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t149622_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,7,0,10,5,4] [11] [] t149622 = true := by
  decide +kernel
def t149621 : CertTree := (.conflictDup 4 7 7 9)
theorem t149621_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,7,10,11,5,4] [] [] t149621 = true := by
  decide +kernel
def t149620 : CertTree := (.branch false t180832 [(2,t180833),(8,t180834)])
theorem t149620_ok : checkTreeNode 12 85 12 [2,1,0,11,8,6,7,10,0,5,4] [] [] t149620 = true := by
  dsimp only [t149620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180832_ok,t180833_ok,t180834_ok]
  decide +kernel
def t149619 : CertTree := (.conflictDup 0 3 4 6)
theorem t149619_ok : checkTreeNode 12 85 12 [2,1,11,0,8,6,7,10,0,5,4] [] [] t149619 = true := by
  decide +kernel
def t149618 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149618_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,7,10,0,5,4] [11] [] t149618 = true := by
  decide +kernel
def t149617 : CertTree := (.branch false t180829 [(2,t180830),(7,t180831)])
theorem t149617_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,7,0,11,5,4] [] [] t149617 = true := by
  dsimp only [t149617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180829_ok,t180830_ok,t180831_ok]
  decide +kernel
def t149616 : CertTree := (.conflictDup 3 5 6 8)
theorem t149616_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,7,11,0,5,4] [] [] t149616 = true := by
  decide +kernel
def t149615 : CertTree := (.conflictDup 2 4 4 7)
theorem t149615_ok : checkTreeNode 12 85 12 [2,1,11,10,8,6,7,0,0,5,4] [] [] t149615 = true := by
  decide +kernel
def t149614 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149614_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,7,0,0,5,4] [11] [] t149614 = true := by
  decide +kernel
def t149613 : CertTree := (.branch false t180826 [(2,t180827),(4,t180828)])
theorem t149613_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,11,10,5,4] [] [] t149613 = true := by
  dsimp only [t149613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180826_ok,t180827_ok,t180828_ok]
  decide +kernel
def t149612 : CertTree := (.conflictDup 3 5 8 11)
theorem t149612_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,7,0,10,5,4] [] [] t149612 = true := by
  decide +kernel
def t149611 : CertTree := (.conflictDup 2 4 8 11)
theorem t149611_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,7,0,10,5,4] [] [] t149611 = true := by
  decide +kernel
def t149610 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149610_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,0,10,5,4] [11] [] t149610 = true := by
  decide +kernel
def t149609 : CertTree := (.branch false t180823 [(2,t180824),(4,t180825)])
theorem t149609_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,10,11,5,4] [] [] t149609 = true := by
  dsimp only [t149609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180823_ok,t180824_ok,t180825_ok]
  decide +kernel
def t149608 : CertTree := (.conflictDup 4 6 6 8)
theorem t149608_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,7,10,0,5,4] [] [] t149608 = true := by
  decide +kernel
def t149607 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t149607_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,7,10,0,5,4] [] [] t149607 = true := by
  decide +kernel
def t149606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149606_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,10,0,5,4] [11] [] t149606 = true := by
  decide +kernel
def t149605 : CertTree := (.conflictDup 4 6 8 10)
theorem t149605_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,7,0,11,5,4] [] [] t149605 = true := by
  decide +kernel
def t149604 : CertTree := (.conflictDup 3 5 6 8)
theorem t149604_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,7,11,0,5,4] [] [] t149604 = true := by
  decide +kernel
def t149603 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t149603_ok : checkTreeNode 12 85 12 [2,1,11,8,10,6,7,0,0,5,4] [] [] t149603 = true := by
  decide +kernel
def t149602 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149602_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,7,0,0,5,4] [11] [] t149602 = true := by
  decide +kernel
def t110401 : CertTree := (.branch false t149722 [(2,t149723),(4,t149724),(5,t149725)])
theorem t110401_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,10,8,5,4] [] [] t110401 = true := by
  dsimp only [t110401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149722_ok,t149723_ok,t149724_ok,t149725_ok]
  decide +kernel
def t110400 : CertTree := (.branch false t149718 [(2,t149719),(4,t149720),(7,t149721)])
theorem t110400_ok : checkTreeNode 12 85 11 [2,1,0,7,0,10,6,0,8,5,4] [] [] t110400 = true := by
  dsimp only [t110400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149718_ok,t149719_ok,t149720_ok,t149721_ok]
  decide +kernel
def t110399 : CertTree := (.conflictDup 3 5 8 11)
theorem t110399_ok : checkTreeNode 12 85 11 [2,1,0,7,10,0,6,0,8,5,4] [] [] t110399 = true := by
  decide +kernel
def t110398 : CertTree := (.conflictDup 2 4 8 11)
theorem t110398_ok : checkTreeNode 12 85 11 [2,1,10,7,0,0,6,0,8,5,4] [] [] t110398 = true := by
  decide +kernel
def t110397 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110397_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,0,8,5,4] [10] [] t110397 = true := by
  decide +kernel
def t110396 : CertTree := (.branch false t149714 [(2,t149715),(4,t149716),(5,t149717)])
theorem t110396_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,8,10,5,4] [] [] t110396 = true := by
  dsimp only [t110396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149714_ok,t149715_ok,t149716_ok,t149717_ok]
  decide +kernel
def t110395 : CertTree := (.branch false t149710 [(2,t149711),(4,t149712),(8,t149713)])
theorem t110395_ok : checkTreeNode 12 85 11 [2,1,0,7,0,10,6,8,0,5,4] [] [] t110395 = true := by
  dsimp only [t110395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149710_ok,t149711_ok,t149712_ok,t149713_ok]
  decide +kernel
def t110394 : CertTree := (.branch false t149706 [(2,t149707),(5,t149708),(8,t149709)])
theorem t110394_ok : checkTreeNode 12 85 11 [2,1,0,7,10,0,6,8,0,5,4] [] [] t110394 = true := by
  dsimp only [t110394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149706_ok,t149707_ok,t149708_ok,t149709_ok]
  decide +kernel
def t110393 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t110393_ok : checkTreeNode 12 85 11 [2,1,10,7,0,0,6,8,0,5,4] [] [] t110393 = true := by
  decide +kernel
def t110392 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110392_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,8,0,5,4] [10] [] t110392 = true := by
  decide +kernel
def t110391 : CertTree := (.branch false t149702 [(2,t149703),(4,t149704),(7,t149705)])
theorem t110391_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,0,10,5,4] [] [] t110391 = true := by
  dsimp only [t110391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149702_ok,t149703_ok,t149704_ok,t149705_ok]
  decide +kernel
def t110390 : CertTree := (.branch false t149698 [(2,t149699),(4,t149700),(8,t149701)])
theorem t110390_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,10,0,5,4] [] [] t110390 = true := by
  dsimp only [t110390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149698_ok,t149699_ok,t149700_ok,t149701_ok]
  decide +kernel
def t110389 : CertTree := (.branch false t149694 [(2,t149695),(7,t149696),(8,t149697)])
theorem t110389_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,6,0,0,5,4] [] [] t110389 = true := by
  dsimp only [t110389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149694_ok,t149695_ok,t149696_ok,t149697_ok]
  decide +kernel
def t110388 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t110388_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,6,0,0,5,4] [] [] t110388 = true := by
  decide +kernel
def t110387 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110387_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,0,0,5,4] [10] [] t110387 = true := by
  decide +kernel
def t110386 : CertTree := (.conflictDup 3 5 8 10)
theorem t110386_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,0,10,5,4] [] [] t110386 = true := by
  decide +kernel
def t110385 : CertTree := (.branch false t149690 [(2,t149691),(5,t149692),(8,t149693)])
theorem t110385_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,10,0,5,4] [] [] t110385 = true := by
  dsimp only [t110385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149690_ok,t149691_ok,t149692_ok,t149693_ok]
  decide +kernel
def t110384 : CertTree := (.branch false t149686 [(2,t149687),(7,t149688),(8,t149689)])
theorem t110384_ok : checkTreeNode 12 85 11 [2,1,0,7,8,10,6,0,0,5,4] [] [] t110384 = true := by
  dsimp only [t110384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149686_ok,t149687_ok,t149688_ok,t149689_ok]
  decide +kernel
def t110383 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t110383_ok : checkTreeNode 12 85 11 [2,1,10,7,8,0,6,0,0,5,4] [] [] t110383 = true := by
  decide +kernel
def t110382 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110382_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,0,0,5,4] [10] [] t110382 = true := by
  decide +kernel
def t110381 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t110381_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,10,7,5,4] [] [] t110381 = true := by
  decide +kernel
def t110380 : CertTree := (.conflictDup 4 6 8 11)
theorem t110380_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,8,0,7,5,4] [] [] t110380 = true := by
  decide +kernel
def t110379 : CertTree := (.branch false t149682 [(2,t149683),(4,t149684),(7,t149685)])
theorem t110379_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,8,0,7,5,4] [] [] t110379 = true := by
  dsimp only [t110379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149682_ok,t149683_ok,t149684_ok,t149685_ok]
  decide +kernel
def t110378 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t110378_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,8,0,7,5,4] [] [] t110378 = true := by
  decide +kernel
def t110377 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t110377_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,0,7,5,4] [10] [] t110377 = true := by
  decide +kernel
def t110376 : CertTree := (.branch false t149678 [(2,t149679),(3,t149680),(6,t149681)])
theorem t110376_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,0,10,7,5,4] [] [] t110376 = true := by
  dsimp only [t110376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149678_ok,t149679_ok,t149680_ok,t149681_ok]
  decide +kernel
def t110375 : CertTree := (.conflictDup 5 7 8 11)
theorem t110375_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,10,0,7,5,4] [] [] t110375 = true := by
  decide +kernel
def t110374 : CertTree := (.branch false t149674 [(2,t149675),(6,t149676),(7,t149677)])
theorem t110374_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,0,0,7,5,4] [] [] t110374 = true := by
  dsimp only [t110374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149674_ok,t149675_ok,t149676_ok,t149677_ok]
  decide +kernel
def t110373 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t110373_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,0,0,7,5,4] [] [] t110373 = true := by
  decide +kernel
def t110372 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t110372_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,0,0,7,5,4] [10] [] t110372 = true := by
  decide +kernel
def t110371 : CertTree := (.branch false t149670 [(2,t149671),(4,t149672),(6,t149673)])
theorem t110371_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,10,7,5,4] [] [] t110371 = true := by
  dsimp only [t110371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149670_ok,t149671_ok,t149672_ok,t149673_ok]
  decide +kernel
def t110370 : CertTree := (.conflictDup 5 7 8 11)
theorem t110370_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,10,0,7,5,4] [] [] t110370 = true := by
  decide +kernel
def t110369 : CertTree := (.conflictDup 4 6 8 11)
theorem t110369_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,0,0,7,5,4] [] [] t110369 = true := by
  decide +kernel
def t110368 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t110368_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,0,0,7,5,4] [] [] t110368 = true := by
  decide +kernel
def t110367 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110367_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,0,7,5,4] [10] [] t110367 = true := by
  decide +kernel
def t110366 : CertTree := (.conflictDup 6 8 8 11)
theorem t110366_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,10,7,8,5,4] [] [] t110366 = true := by
  decide +kernel
def t110365 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t110365_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,0,7,8,5,4] [] [] t110365 = true := by
  decide +kernel
def t110364 : CertTree := (.branch false t149666 [(2,t149667),(4,t149668),(6,t149669)])
theorem t110364_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,0,7,8,5,4] [] [] t110364 = true := by
  dsimp only [t110364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149666_ok,t149667_ok,t149668_ok,t149669_ok]
  decide +kernel
def t110363 : CertTree := (.conflictDup 0 3 8 10)
theorem t110363_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,0,7,8,5,4] [] [] t110363 = true := by
  decide +kernel
def t110362 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t110362_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,0,7,8,5,4] [10] [] t110362 = true := by
  decide +kernel
def t110361 : CertTree := (.conflictDup 6 8 8 10)
theorem t110361_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,7,10,5,4] [] [] t110361 = true := by
  decide +kernel
def t110360 : CertTree := (.branch false t149662 [(2,t149663),(3,t149664),(8,t149665)])
theorem t110360_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,8,7,0,5,4] [] [] t110360 = true := by
  dsimp only [t110360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149662_ok,t149663_ok,t149664_ok,t149665_ok]
  decide +kernel
def t110359 : CertTree := (.branch false t149658 [(2,t149659),(4,t149660),(8,t149661)])
theorem t110359_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,8,7,0,5,4] [] [] t110359 = true := by
  dsimp only [t110359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149658_ok,t149659_ok,t149660_ok,t149661_ok]
  decide +kernel
def t110358 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t110358_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,8,7,0,5,4] [] [] t110358 = true := by
  decide +kernel
def t110357 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t110357_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,7,0,5,4] [10] [] t110357 = true := by
  decide +kernel
def t110356 : CertTree := (.branch false t149654 [(2,t149655),(3,t149656),(6,t149657)])
theorem t110356_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,0,7,10,5,4] [] [] t110356 = true := by
  dsimp only [t110356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149654_ok,t149655_ok,t149656_ok,t149657_ok]
  decide +kernel
def t110355 : CertTree := (.branch false t149650 [(2,t149651),(3,t149652),(8,t149653)])
theorem t110355_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,10,7,0,5,4] [] [] t110355 = true := by
  dsimp only [t110355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149650_ok,t149651_ok,t149652_ok,t149653_ok]
  decide +kernel
def t110354 : CertTree := (.branch false t149646 [(2,t149647),(6,t149648),(8,t149649)])
theorem t110354_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,0,7,0,5,4] [] [] t110354 = true := by
  dsimp only [t110354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149646_ok,t149647_ok,t149648_ok,t149649_ok]
  decide +kernel
def t110353 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t110353_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,0,7,0,5,4] [] [] t110353 = true := by
  decide +kernel
def t110352 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110352_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,0,7,0,5,4] [10] [] t110352 = true := by
  decide +kernel
def t110351 : CertTree := (.branch false t149642 [(2,t149643),(4,t149644),(6,t149645)])
theorem t110351_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,7,10,5,4] [] [] t110351 = true := by
  dsimp only [t110351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149642_ok,t149643_ok,t149644_ok,t149645_ok]
  decide +kernel
def t110350 : CertTree := (.branch false t149638 [(2,t149639),(4,t149640),(8,t149641)])
theorem t110350_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,10,7,0,5,4] [] [] t110350 = true := by
  dsimp only [t110350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149638_ok,t149639_ok,t149640_ok,t149641_ok]
  decide +kernel
def t110349 : CertTree := (.branch false t149634 [(2,t149635),(6,t149636),(8,t149637)])
theorem t110349_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,0,7,0,5,4] [] [] t110349 = true := by
  dsimp only [t110349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149634_ok,t149635_ok,t149636_ok,t149637_ok]
  decide +kernel
def t110348 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t110348_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,0,7,0,5,4] [] [] t110348 = true := by
  decide +kernel
def t110347 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110347_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,7,0,5,4] [10] [] t110347 = true := by
  decide +kernel
def t110346 : CertTree := (.conflictDup 6 8 8 10)
theorem t110346_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,7,8,10,5,4] [] [] t110346 = true := by
  decide +kernel
def t110345 : CertTree := (.branch false t149630 [(2,t149631),(3,t149632),(8,t149633)])
theorem t110345_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,7,8,0,5,4] [] [] t110345 = true := by
  dsimp only [t110345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149630_ok,t149631_ok,t149632_ok,t149633_ok]
  decide +kernel
def t110344 : CertTree := (.branch false t149626 [(2,t149627),(4,t149628),(8,t149629)])
theorem t110344_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,7,8,0,5,4] [] [] t110344 = true := by
  dsimp only [t110344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149626_ok,t149627_ok,t149628_ok,t149629_ok]
  decide +kernel
def t110343 : CertTree := (.conflictDup 0 3 5 7)
theorem t110343_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,7,8,0,5,4] [] [] t110343 = true := by
  decide +kernel
def t110342 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t110342_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,7,8,0,5,4] [10] [] t110342 = true := by
  decide +kernel
def t110341 : CertTree := (.branch false t149622 [(2,t149623),(3,t149624),(7,t149625)])
theorem t110341_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,7,0,10,5,4] [] [] t110341 = true := by
  dsimp only [t110341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149622_ok,t149623_ok,t149624_ok,t149625_ok]
  decide +kernel
def t110340 : CertTree := (.branch false t149618 [(2,t149619),(3,t149620),(8,t149621)])
theorem t110340_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,7,10,0,5,4] [] [] t110340 = true := by
  dsimp only [t110340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149618_ok,t149619_ok,t149620_ok,t149621_ok]
  decide +kernel
def t110339 : CertTree := (.branch false t149614 [(2,t149615),(7,t149616),(8,t149617)])
theorem t110339_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,7,0,0,5,4] [] [] t110339 = true := by
  dsimp only [t110339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149614_ok,t149615_ok,t149616_ok,t149617_ok]
  decide +kernel
def t110338 : CertTree := (.conflictDup 0 3 5 7)
theorem t110338_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,7,0,0,5,4] [] [] t110338 = true := by
  decide +kernel
def t110337 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t110337_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,7,0,0,5,4] [10] [] t110337 = true := by
  decide +kernel
def t110336 : CertTree := (.branch false t149610 [(2,t149611),(4,t149612),(7,t149613)])
theorem t110336_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,7,0,10,5,4] [] [] t110336 = true := by
  dsimp only [t110336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149610_ok,t149611_ok,t149612_ok,t149613_ok]
  decide +kernel
def t110335 : CertTree := (.branch false t149606 [(2,t149607),(4,t149608),(8,t149609)])
theorem t110335_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,7,10,0,5,4] [] [] t110335 = true := by
  dsimp only [t110335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149606_ok,t149607_ok,t149608_ok,t149609_ok]
  decide +kernel
def t110334 : CertTree := (.branch false t149602 [(2,t149603),(7,t149604),(8,t149605)])
theorem t110334_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,7,0,0,5,4] [] [] t110334 = true := by
  dsimp only [t110334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149602_ok,t149603_ok,t149604_ok,t149605_ok]
  decide +kernel
def t110333 : CertTree := (.conflictDup 0 3 5 7)
theorem t110333_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,7,0,0,5,4] [] [] t110333 = true := by
  decide +kernel
def t110332 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110332_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,7,0,0,5,4] [10] [] t110332 = true := by
  decide +kernel
def t72440 : CertTree := (.branch false t110397 [(2,t110398),(4,t110399),(5,t110400),(7,t110401)])
theorem t72440_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,0,8,5,4] [] [] t72440 = true := by
  dsimp only [t72440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110397_ok,t110398_ok,t110399_ok,t110400_ok,t110401_ok]
  decide +kernel
def t72439 : CertTree := (.branch false t110392 [(2,t110393),(4,t110394),(5,t110395),(8,t110396)])
theorem t72439_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,8,0,5,4] [] [] t72439 = true := by
  dsimp only [t72439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110392_ok,t110393_ok,t110394_ok,t110395_ok,t110396_ok]
  decide +kernel
def t72438 : CertTree := (.branch false t110387 [(2,t110388),(4,t110389),(7,t110390),(8,t110391)])
theorem t72438_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,0,0,5,4] [] [] t72438 = true := by
  dsimp only [t72438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110387_ok,t110388_ok,t110389_ok,t110390_ok,t110391_ok]
  decide +kernel
def t72437 : CertTree := (.branch false t110382 [(2,t110383),(5,t110384),(7,t110385),(8,t110386)])
theorem t72437_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,6,0,0,5,4] [] [] t72437 = true := by
  dsimp only [t72437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110382_ok,t110383_ok,t110384_ok,t110385_ok,t110386_ok]
  decide +kernel
def t72436 : CertTree := (.branch false t110377 [(2,t110378),(3,t110379),(4,t110380),(7,t110381)])
theorem t72436_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,0,7,5,4] [] [] t72436 = true := by
  dsimp only [t72436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110377_ok,t110378_ok,t110379_ok,t110380_ok,t110381_ok]
  decide +kernel
def t72435 : CertTree := (.branch false t110372 [(2,t110373),(3,t110374),(6,t110375),(7,t110376)])
theorem t72435_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,0,7,5,4] [] [] t72435 = true := by
  dsimp only [t72435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110372_ok,t110373_ok,t110374_ok,t110375_ok,t110376_ok]
  decide +kernel
def t72434 : CertTree := (.branch false t110367 [(2,t110368),(4,t110369),(6,t110370),(7,t110371)])
theorem t72434_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,0,7,5,4] [] [] t72434 = true := by
  dsimp only [t72434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110367_ok,t110368_ok,t110369_ok,t110370_ok,t110371_ok]
  decide +kernel
def t72433 : CertTree := (.branch false t110362 [(2,t110363),(3,t110364),(4,t110365),(6,t110366)])
theorem t72433_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,0,7,8,5,4] [] [] t72433 = true := by
  dsimp only [t72433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110362_ok,t110363_ok,t110364_ok,t110365_ok,t110366_ok]
  decide +kernel
def t72432 : CertTree := (.branch false t110357 [(2,t110358),(3,t110359),(4,t110360),(8,t110361)])
theorem t72432_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,7,0,5,4] [] [] t72432 = true := by
  dsimp only [t72432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110357_ok,t110358_ok,t110359_ok,t110360_ok,t110361_ok]
  decide +kernel
def t72431 : CertTree := (.branch false t110352 [(2,t110353),(3,t110354),(6,t110355),(8,t110356)])
theorem t72431_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,7,0,5,4] [] [] t72431 = true := by
  dsimp only [t72431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110352_ok,t110353_ok,t110354_ok,t110355_ok,t110356_ok]
  decide +kernel
def t72430 : CertTree := (.branch false t110347 [(2,t110348),(4,t110349),(6,t110350),(8,t110351)])
theorem t72430_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,7,0,5,4] [] [] t72430 = true := by
  dsimp only [t72430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110347_ok,t110348_ok,t110349_ok,t110350_ok,t110351_ok]
  decide +kernel
def t72429 : CertTree := (.branch false t110342 [(2,t110343),(3,t110344),(4,t110345),(8,t110346)])
theorem t72429_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,7,8,0,5,4] [] [] t72429 = true := by
  dsimp only [t72429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110342_ok,t110343_ok,t110344_ok,t110345_ok,t110346_ok]
  decide +kernel
def t72428 : CertTree := (.branch false t110337 [(2,t110338),(3,t110339),(7,t110340),(8,t110341)])
theorem t72428_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,0,0,5,4] [] [] t72428 = true := by
  dsimp only [t72428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110337_ok,t110338_ok,t110339_ok,t110340_ok,t110341_ok]
  decide +kernel
def t72427 : CertTree := (.branch false t110332 [(2,t110333),(4,t110334),(7,t110335),(8,t110336)])
theorem t72427_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,0,0,5,4] [] [] t72427 = true := by
  dsimp only [t72427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110332_ok,t110333_ok,t110334_ok,t110335_ok,t110336_ok]
  decide +kernel
def t38931 : CertTree := (.advance 9 11 t72440)
theorem t38931_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,8,5,4] [] [] t38931 = true := by
  dsimp only [t38931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72440_ok]
  decide +kernel
def t38930 : CertTree := (.advance 9 11 t72439)
theorem t38930_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,8,0,5,4] [] [] t38930 = true := by
  dsimp only [t38930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72439_ok]
  decide +kernel
def t38929 : CertTree := (.advance 9 11 t72438)
theorem t38929_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,6,0,0,5,4] [] [] t38929 = true := by
  dsimp only [t38929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72438_ok]
  decide +kernel
def t38928 : CertTree := (.advance 9 11 t72437)
theorem t38928_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,6,0,0,5,4] [] [] t38928 = true := by
  dsimp only [t38928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72437_ok]
  decide +kernel
def t38927 : CertTree := (.conflictDup 1 3 9 11)
theorem t38927_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,6,0,0,5,4] [] [] t38927 = true := by
  decide +kernel
def t38926 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t38926_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,0,5,4] [8] [] t38926 = true := by
  decide +kernel
def t38925 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t38925_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,8,7,5,4] [] [] t38925 = true := by
  decide +kernel
def t38924 : CertTree := (.advance 9 11 t72436)
theorem t38924_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,0,7,5,4] [] [] t38924 = true := by
  dsimp only [t38924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72436_ok]
  decide +kernel
def t38923 : CertTree := (.advance 9 11 t72435)
theorem t38923_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,0,7,5,4] [] [] t38923 = true := by
  dsimp only [t38923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72435_ok]
  decide +kernel
def t38922 : CertTree := (.advance 9 11 t72434)
theorem t38922_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,0,7,5,4] [] [] t38922 = true := by
  dsimp only [t38922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72434_ok]
  decide +kernel
def t38921 : CertTree := (.conflictDup 1 3 9 11)
theorem t38921_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,0,7,5,4] [] [] t38921 = true := by
  decide +kernel
def t38920 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t38920_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,0,7,5,4] [8] [] t38920 = true := by
  decide +kernel
def t38919 : CertTree := (.advance 9 11 t72433)
theorem t38919_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,7,8,5,4] [] [] t38919 = true := by
  dsimp only [t38919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72433_ok]
  decide +kernel
def t38918 : CertTree := (.advance 9 11 t72432)
theorem t38918_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,7,0,5,4] [] [] t38918 = true := by
  dsimp only [t38918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72432_ok]
  decide +kernel
def t38917 : CertTree := (.advance 9 11 t72431)
theorem t38917_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,7,0,5,4] [] [] t38917 = true := by
  dsimp only [t38917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72431_ok]
  decide +kernel
def t38916 : CertTree := (.advance 9 11 t72430)
theorem t38916_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,7,0,5,4] [] [] t38916 = true := by
  dsimp only [t38916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72430_ok]
  decide +kernel
def t38915 : CertTree := (.conflictDup 1 3 9 11)
theorem t38915_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,7,0,5,4] [] [] t38915 = true := by
  decide +kernel
def t38914 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t38914_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,7,0,5,4] [8] [] t38914 = true := by
  decide +kernel
def t38913 : CertTree := (.conflictDup 5 7 8 10)
theorem t38913_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,8,5,4] [] [] t38913 = true := by
  decide +kernel
def t38912 : CertTree := (.advance 9 11 t72429)
theorem t38912_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,8,0,5,4] [] [] t38912 = true := by
  dsimp only [t38912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72429_ok]
  decide +kernel
def t38911 : CertTree := (.advance 9 11 t72428)
theorem t38911_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,7,0,0,5,4] [] [] t38911 = true := by
  dsimp only [t38911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72428_ok]
  decide +kernel
def t38910 : CertTree := (.advance 9 11 t72427)
theorem t38910_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,7,0,0,5,4] [] [] t38910 = true := by
  dsimp only [t38910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72427_ok]
  decide +kernel
def t38909 : CertTree := (.conflictDup 1 3 9 11)
theorem t38909_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,7,0,0,5,4] [] [] t38909 = true := by
  decide +kernel
def t38908 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t38908_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,0,5,4] [8] [] t38908 = true := by
  decide +kernel
def t19318 : CertTree := (.branch false t38926 [(2,t38927),(4,t38928),(5,t38929),(7,t38930),(8,t38931)])
theorem t19318_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,6,0,0,5,4] [] [] t19318 = true := by
  dsimp only [t19318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38926_ok,t38927_ok,t38928_ok,t38929_ok,t38930_ok,t38931_ok]
  decide +kernel
def t19317 : CertTree := (.dual 10001 [(526,p 0x174c841c79a58841842082102),(527,p 0x174c841c79a2908),(526,p 0x1744841c79a2908),(526,p 0x1744841c7962108),(527,p 0x1744841c6962108),(526,p 0x5484206962108),(3158,p 0x84206962108),(526,p 0x162108)] [])
theorem t19317_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,6,0,0,5,4] [] [] t19317 = true := by
  decide +kernel
def t19316 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t19316_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,0,5,4] [7] [] t19316 = true := by
  decide +kernel
def t19315 : CertTree := (.branch false t38920 [(2,t38921),(3,t38922),(4,t38923),(6,t38924),(7,t38925)])
theorem t19315_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,7,5,4] [] [] t19315 = true := by
  dsimp only [t19315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38920_ok,t38921_ok,t38922_ok,t38923_ok,t38924_ok,t38925_ok]
  decide +kernel
def t19314 : CertTree := (.branch false t38914 [(2,t38915),(3,t38916),(4,t38917),(6,t38918),(8,t38919)])
theorem t19314_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,7,0,5,4] [] [] t19314 = true := by
  dsimp only [t19314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38914_ok,t38915_ok,t38916_ok,t38917_ok,t38918_ok,t38919_ok]
  decide +kernel
def t19313 : CertTree := (.branch false t38908 [(2,t38909),(3,t38910),(4,t38911),(7,t38912),(8,t38913)])
theorem t19313_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,7,0,0,5,4] [] [] t19313 = true := by
  dsimp only [t19313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38908_ok,t38909_ok,t38910_ok,t38911_ok,t38912_ok,t38913_ok]
  decide +kernel
end Pure12L85
